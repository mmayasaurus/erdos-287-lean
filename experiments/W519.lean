module
public import W518
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w519P : Nat := 592600274207
def w519H : Nat := w519P^284
def w519N : Nat := 2*w519H
def w519Q : Nat := w519N-1
def w519U : Nat := 13590*(w519Q/5000)
private theorem w519BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w519BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w519BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w519BasePrime379 : Nat.Prime 379 := by norm_num
private theorem w519BasePrime139681 : Nat.Prime 139681 := by norm_num
private theorem w519BasePrime592600274207 : Nat.Prime 592600274207 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(29,1),(193,1),(379,1),(139681,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w519BasePrime2 | exact w519BasePrime29 | exact w519BasePrime193 | exact w519BasePrime379 | exact w519BasePrime139681
  · decide +kernel
theorem w519PrimeP : w519P.Prime := w519BasePrime592600274207
theorem w519PrimeQ : w519Q.Prime :=
  companion_pair_pocklington w519P 284 w519Q w519N 5 11109 w519PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w519Window : intervalExcluded (w519Q+1) w519U :=
  prime_power_adjacent_window_both w519Q 0 w519P 283 w519Q w519U 2 5
    w519PrimeQ w519PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w519Complete : intervalExcluded 2 w519U :=
  intervalExcluded_join _ _ _ _ w518Complete w519Window (by decide +kernel)
theorem gap_at_least_three_w519 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w519U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w519Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w519PrimeQ
#print axioms w519Window
#print axioms gap_at_least_three_w519
end Erdos287
