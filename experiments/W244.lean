module
public import W243
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w244P : Nat := 1155969980587
def w244H : Nat := w244P^273
def w244N : Nat := 2*w244H
def w244Q : Nat := w244N-1
def w244U : Nat := 13590*(w244Q/5000)
private theorem w244BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w244BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w244BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w244BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w244BasePrime306829 : Nat.Prime 306829 := by norm_num
private theorem w244BasePrime3681949 : Nat.Prime 3681949 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(306829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w244BasePrime2 | exact w244BasePrime3 | exact w244BasePrime306829
  · decide +kernel
private theorem w244BasePrime3380029183 : Nat.Prime 3380029183 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(17,1),(3681949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w244BasePrime2 | exact w244BasePrime3 | exact w244BasePrime17 | exact w244BasePrime3681949
  · decide +kernel
private theorem w244BasePrime1155969980587 : Nat.Prime 1155969980587 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(19,1),(3380029183,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w244BasePrime2 | exact w244BasePrime3 | exact w244BasePrime19 | exact w244BasePrime3380029183
  · decide +kernel
theorem w244PrimeP : w244P.Prime := w244BasePrime1155969980587
theorem w244PrimeQ : w244Q.Prime :=
  companion_pair_pocklington w244P 273 w244Q w244N 3 10942 w244PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w244Window : intervalExcluded (w244Q+1) w244U :=
  prime_power_adjacent_window_both w244Q 0 w244P 272 w244Q w244U 2 5
    w244PrimeQ w244PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w244Complete : intervalExcluded 2 w244U :=
  intervalExcluded_join _ _ _ _ w243Complete w244Window (by decide +kernel)
theorem gap_at_least_three_w244 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w244U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w244Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w244PrimeQ
#print axioms w244Window
#print axioms gap_at_least_three_w244
end Erdos287
