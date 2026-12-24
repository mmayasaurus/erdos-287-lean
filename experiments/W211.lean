module
public import W210
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w211P : Nat := 7938397
def w211H : Nat := w211P^476
def w211N : Nat := 6*w211H
def w211Q : Nat := w211N+1
def w211U : Nat := 13590*(w211N/5000)
private theorem w211BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w211BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w211BasePrime220511 : Nat.Prime 220511 := by norm_num
private theorem w211BasePrime7938397 : Nat.Prime 7938397 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(220511,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w211BasePrime2 | exact w211BasePrime3 | exact w211BasePrime220511
  · decide +kernel
theorem w211PrimeP : w211P.Prime := w211BasePrime7938397
theorem w211PrimeQ : w211Q.Prime :=
  prime_power_pocklington_fast w211P 476 w211Q 2 w211PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w211Window : intervalExcluded (w211N+1) w211U :=
  prime_power_adjacent_window w211P 475 w211Q w211N w211U 16 2
    w211PrimeP w211PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w211Complete : intervalExcluded 2 w211U :=
  intervalExcluded_join _ _ _ _ w210Complete w211Window (by decide +kernel)
theorem gap_at_least_three_w211 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w211U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w211Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w211PrimeQ
#print axioms w211Window
#print axioms gap_at_least_three_w211
end Erdos287
