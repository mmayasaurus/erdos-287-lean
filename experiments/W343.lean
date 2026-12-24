module
public import W342
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w343P : Nat := 19419309857
def w343H : Nat := w343P^322
def w343N : Nat := 4*w343H
def w343Q : Nat := w343N+1
def w343U : Nat := 13590*(w343N/5000)
private theorem w343BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w343BasePrime34369 : Nat.Prime 34369 := by norm_num
private theorem w343BasePrime17657 : Nat.Prime 17657 := by norm_num
private theorem w343BasePrime19419309857 : Nat.Prime 19419309857 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(34369,1),(17657,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w343BasePrime2 | exact w343BasePrime34369 | exact w343BasePrime17657
  · decide +kernel
theorem w343PrimeP : w343P.Prime := w343BasePrime19419309857
theorem w343PrimeQ : w343Q.Prime :=
  prime_power_pocklington_fast w343P 322 w343Q 2 w343PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w343Window : intervalExcluded (w343N+1) w343U :=
  prime_power_adjacent_window w343P 321 w343Q w343N w343U 10 2
    w343PrimeP w343PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w343Complete : intervalExcluded 2 w343U :=
  intervalExcluded_join _ _ _ _ w342Complete w343Window (by decide +kernel)
theorem gap_at_least_three_w343 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w343U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w343Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w343PrimeQ
#print axioms w343Window
#print axioms gap_at_least_three_w343
end Erdos287
