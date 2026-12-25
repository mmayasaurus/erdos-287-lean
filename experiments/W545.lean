module
public import W544
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w545P : Nat := 116805683
def w545H : Nat := w545P^415
def w545N : Nat := 4*w545H
def w545Q : Nat := w545N-1
def w545U : Nat := 13590*(w545Q/5000)
private theorem w545BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w545BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w545BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w545BasePrime21841 : Nat.Prime 21841 := by norm_num
private theorem w545BasePrime8343263 : Nat.Prime 8343263 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(191,1),(21841,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w545BasePrime2 | exact w545BasePrime191 | exact w545BasePrime21841
  · decide +kernel
private theorem w545BasePrime116805683 : Nat.Prime 116805683 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(8343263,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w545BasePrime2 | exact w545BasePrime7 | exact w545BasePrime8343263
  · decide +kernel
theorem w545PrimeP : w545P.Prime := w545BasePrime116805683
theorem w545PrimeQ : w545Q.Prime :=
  companion_pair_pocklington w545P 415 w545Q w545N 3 11125 w545PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w545Window : intervalExcluded (w545Q+1) w545U :=
  prime_power_adjacent_window_both w545Q 0 w545P 414 w545Q w545U 2 10
    w545PrimeQ w545PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w545Complete : intervalExcluded 2 w545U :=
  intervalExcluded_join _ _ _ _ w544Complete w545Window (by decide +kernel)
theorem gap_at_least_three_w545 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w545U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w545Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w545PrimeQ
#print axioms w545Window
#print axioms gap_at_least_three_w545
end Erdos287
