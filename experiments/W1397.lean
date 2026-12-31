module
public import W1396
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1397P : Nat := 2810503
def w1397H : Nat := w1397P^544
def w1397N : Nat := 6*w1397H
def w1397Q : Nat := w1397N+1
def w1397U : Nat := 13590*(w1397N/5000)
private theorem w1397BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1397BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1397BasePrime156139 : Nat.Prime 156139 := by norm_num
private theorem w1397BasePrime2810503 : Nat.Prime 2810503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(156139,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1397BasePrime2 | exact w1397BasePrime3 | exact w1397BasePrime156139
  · decide +kernel
theorem w1397PrimeP : w1397P.Prime := w1397BasePrime2810503
theorem w1397PrimeQ : w1397Q.Prime :=
  prime_power_pocklington_fast w1397P 544 w1397Q 2 w1397PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1397Window : intervalExcluded (w1397N+1) w1397U :=
  prime_power_adjacent_window w1397P 543 w1397Q w1397N w1397U 16 2
    w1397PrimeP w1397PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1397Complete : intervalExcluded 2 w1397U :=
  intervalExcluded_join _ _ _ _ w1396Complete w1397Window (by decide +kernel)
theorem gap_at_least_three_w1397 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1397U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1397Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1397PrimeQ
#print axioms w1397Window
#print axioms gap_at_least_three_w1397
end Erdos287
