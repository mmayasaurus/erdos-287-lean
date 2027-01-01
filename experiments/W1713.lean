module
public import W1712
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1713P : Nat := 205734601
def w1713H : Nat := w1713P^429
def w1713N : Nat := 2*w1713H
def w1713Q : Nat := w1713N-1
def w1713U : Nat := 13590*(w1713Q/5000)
private theorem w1713BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1713BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1713BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1713BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1713BasePrime1229 : Nat.Prime 1229 := by norm_num
private theorem w1713BasePrime205734601 : Nat.Prime 205734601 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,3),(3,3),(5,2),(31,1),(1229,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1713BasePrime2 | exact w1713BasePrime3 | exact w1713BasePrime5 | exact w1713BasePrime31 | exact w1713BasePrime1229
  · decide +kernel
theorem w1713PrimeP : w1713P.Prime := w1713BasePrime205734601
theorem w1713PrimeQ : w1713Q.Prime :=
  companion_pair_pocklington w1713P 429 w1713Q w1713N 11 11850 w1713PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1713Window : intervalExcluded (w1713Q+1) w1713U :=
  prime_power_adjacent_window_both w1713Q 0 w1713P 428 w1713Q w1713U 2 5
    w1713PrimeQ w1713PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1713Complete : intervalExcluded 2 w1713U :=
  intervalExcluded_join _ _ _ _ w1712Complete w1713Window (by decide +kernel)
theorem gap_at_least_three_w1713 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1713U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1713Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1713PrimeQ
#print axioms w1713Window
#print axioms gap_at_least_three_w1713
end Erdos287
