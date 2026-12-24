module
public import W304
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w305P : Nat := 689232293
def w305H : Nat := w305P^374
def w305N : Nat := 2*w305H
def w305Q : Nat := w305N-1
def w305U : Nat := 13590*(w305Q/5000)
private theorem w305BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w305BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w305BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w305BasePrime229 : Nat.Prime 229 := by norm_num
private theorem w305BasePrime6323 : Nat.Prime 6323 := by norm_num
private theorem w305BasePrime689232293 : Nat.Prime 689232293 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(17,1),(229,1),(6323,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w305BasePrime2 | exact w305BasePrime7 | exact w305BasePrime17 | exact w305BasePrime229 | exact w305BasePrime6323
  · decide +kernel
theorem w305PrimeP : w305P.Prime := w305BasePrime689232293
theorem w305PrimeQ : w305Q.Prime :=
  companion_pair_pocklington w305P 374 w305Q w305N 3 10983 w305PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w305Window : intervalExcluded (w305Q+1) w305U :=
  prime_power_adjacent_window_both w305Q 0 w305P 373 w305Q w305U 2 5
    w305PrimeQ w305PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w305Complete : intervalExcluded 2 w305U :=
  intervalExcluded_join _ _ _ _ w304Complete w305Window (by decide +kernel)
theorem gap_at_least_three_w305 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w305U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w305Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w305PrimeQ
#print axioms w305Window
#print axioms gap_at_least_three_w305
end Erdos287
