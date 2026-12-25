module
public import W590
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w591P : Nat := 128247941
def w591H : Nat := w591P^414
def w591N : Nat := 2*w591H
def w591Q : Nat := w591N-1
def w591U : Nat := 13590*(w591Q/5000)
private theorem w591BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w591BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w591BasePrime1291 : Nat.Prime 1291 := by norm_num
private theorem w591BasePrime4967 : Nat.Prime 4967 := by norm_num
private theorem w591BasePrime128247941 : Nat.Prime 128247941 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(1291,1),(4967,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w591BasePrime2 | exact w591BasePrime5 | exact w591BasePrime1291 | exact w591BasePrime4967
  · decide +kernel
theorem w591PrimeP : w591P.Prime := w591BasePrime128247941
theorem w591PrimeQ : w591Q.Prime :=
  companion_pair_pocklington w591P 414 w591Q w591N 9 11153 w591PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w591Window : intervalExcluded (w591Q+1) w591U :=
  prime_power_adjacent_window_both w591Q 0 w591P 413 w591Q w591U 2 5
    w591PrimeQ w591PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w591Complete : intervalExcluded 2 w591U :=
  intervalExcluded_join _ _ _ _ w590Complete w591Window (by decide +kernel)
theorem gap_at_least_three_w591 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w591U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w591Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w591PrimeQ
#print axioms w591Window
#print axioms gap_at_least_three_w591
end Erdos287
