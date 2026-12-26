module
public import W741
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w742P : Nat := 1668983
def w742H : Nat := w742P^544
def w742N : Nat := 2*w742H
def w742Q : Nat := w742N-1
def w742U : Nat := 13590*(w742Q/5000)
private theorem w742BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w742BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w742BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w742BasePrime1229 : Nat.Prime 1229 := by norm_num
private theorem w742BasePrime1668983 : Nat.Prime 1668983 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(97,1),(1229,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w742BasePrime2 | exact w742BasePrime7 | exact w742BasePrime97 | exact w742BasePrime1229
  · decide +kernel
theorem w742PrimeP : w742P.Prime := w742BasePrime1668983
theorem w742PrimeQ : w742Q.Prime :=
  companion_pair_pocklington w742P 544 w742Q w742N 9 11247 w742PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w742Window : intervalExcluded (w742Q+1) w742U :=
  prime_power_adjacent_window_both w742Q 0 w742P 543 w742Q w742U 2 5
    w742PrimeQ w742PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w742Complete : intervalExcluded 2 w742U :=
  intervalExcluded_join _ _ _ _ w741Complete w742Window (by decide +kernel)
theorem gap_at_least_three_w742 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w742U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w742Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w742PrimeQ
#print axioms w742Window
#print axioms gap_at_least_three_w742
end Erdos287
