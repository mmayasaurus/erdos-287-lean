module
public import W371
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w372P : Nat := 1877723
def w372H : Nat := w372P^529
def w372N : Nat := 4*w372H
def w372Q : Nat := w372N-1
def w372U : Nat := 13590*(w372Q/5000)
private theorem w372BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w372BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w372BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w372BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w372BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w372BasePrime1877723 : Nat.Prime 1877723 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(11,1),(89,1),(137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w372BasePrime2 | exact w372BasePrime7 | exact w372BasePrime11 | exact w372BasePrime89 | exact w372BasePrime137
  · decide +kernel
theorem w372PrimeP : w372P.Prime := w372BasePrime1877723
theorem w372PrimeQ : w372Q.Prime :=
  companion_pair_pocklington w372P 529 w372Q w372N 4 11028 w372PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w372Window : intervalExcluded (w372Q+1) w372U :=
  prime_power_adjacent_window_both w372Q 0 w372P 528 w372Q w372U 2 10
    w372PrimeQ w372PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w372Complete : intervalExcluded 2 w372U :=
  intervalExcluded_join _ _ _ _ w371Complete w372Window (by decide +kernel)
theorem gap_at_least_three_w372 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w372U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w372Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w372PrimeQ
#print axioms w372Window
#print axioms gap_at_least_three_w372
end Erdos287
