module
public import W1289
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1290P : Nat := 51985873
def w1290H : Nat := w1290P^452
def w1290N : Nat := 6*w1290H
def w1290Q : Nat := w1290N+1
def w1290U : Nat := 13590*(w1290N/5000)
private theorem w1290BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1290BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1290BasePrime361013 : Nat.Prime 361013 := by norm_num
private theorem w1290BasePrime51985873 : Nat.Prime 51985873 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,4),(3,2),(361013,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1290BasePrime2 | exact w1290BasePrime3 | exact w1290BasePrime361013
  · decide +kernel
theorem w1290PrimeP : w1290P.Prime := w1290BasePrime51985873
theorem w1290PrimeQ : w1290Q.Prime :=
  prime_power_pocklington_fast w1290P 452 w1290Q 2 w1290PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1290Window : intervalExcluded (w1290N+1) w1290U :=
  prime_power_adjacent_window w1290P 451 w1290Q w1290N w1290U 16 2
    w1290PrimeP w1290PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1290Complete : intervalExcluded 2 w1290U :=
  intervalExcluded_join _ _ _ _ w1289Complete w1290Window (by decide +kernel)
theorem gap_at_least_three_w1290 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1290U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1290Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1290PrimeQ
#print axioms w1290Window
#print axioms gap_at_least_three_w1290
end Erdos287
