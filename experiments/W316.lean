module
public import W315
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w316P : Nat := 23245973
def w316H : Nat := w316P^449
def w316N : Nat := 2*w316H
def w316Q : Nat := w316N+1
def w316U : Nat := 13590*(w316N/5000)
private theorem w316BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w316BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w316BasePrime135151 : Nat.Prime 135151 := by norm_num
private theorem w316BasePrime23245973 : Nat.Prime 23245973 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(43,1),(135151,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w316BasePrime2 | exact w316BasePrime43 | exact w316BasePrime135151
  · decide +kernel
theorem w316PrimeP : w316P.Prime := w316BasePrime23245973
theorem w316PrimeQ : w316Q.Prime :=
  prime_power_pocklington_fast w316P 449 w316Q 2 w316PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w316Window : intervalExcluded (w316N+1) w316U :=
  prime_power_adjacent_window w316P 448 w316Q w316N w316U 5 2
    w316PrimeP w316PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w316Complete : intervalExcluded 2 w316U :=
  intervalExcluded_join _ _ _ _ w315Complete w316Window (by decide +kernel)
theorem gap_at_least_three_w316 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w316U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w316Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w316PrimeQ
#print axioms w316Window
#print axioms gap_at_least_three_w316
end Erdos287
