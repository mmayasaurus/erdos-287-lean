module
public import W908
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w909P : Nat := 8514797
def w909H : Nat := w909P^493
def w909N : Nat := 6*w909H
def w909Q : Nat := w909N-1
def w909U : Nat := 13590*(w909Q/5000)
private theorem w909BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w909BasePrime673 : Nat.Prime 673 := by norm_num
private theorem w909BasePrime3163 : Nat.Prime 3163 := by norm_num
private theorem w909BasePrime8514797 : Nat.Prime 8514797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(673,1),(3163,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w909BasePrime2 | exact w909BasePrime673 | exact w909BasePrime3163
  · decide +kernel
theorem w909PrimeP : w909P.Prime := w909BasePrime8514797
theorem w909PrimeQ : w909Q.Prime :=
  companion_pair_pocklington w909P 493 w909Q w909N 4 11354 w909PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w909Window : intervalExcluded (w909Q+1) w909U :=
  prime_power_adjacent_window_both w909Q 0 w909P 492 w909Q w909U 2 16
    w909PrimeQ w909PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w909Complete : intervalExcluded 2 w909U :=
  intervalExcluded_join _ _ _ _ w908Complete w909Window (by decide +kernel)
theorem gap_at_least_three_w909 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w909U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w909Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w909PrimeQ
#print axioms w909Window
#print axioms gap_at_least_three_w909
end Erdos287
