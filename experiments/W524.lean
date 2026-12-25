module
public import W523
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w524P : Nat := 12566863
def w524H : Nat := w524P^471
def w524N : Nat := 6*w524H
def w524Q : Nat := w524N-1
def w524U : Nat := 13590*(w524Q/5000)
private theorem w524BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w524BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w524BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w524BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w524BasePrime9067 : Nat.Prime 9067 := by norm_num
private theorem w524BasePrime12566863 : Nat.Prime 12566863 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,2),(7,1),(11,1),(9067,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w524BasePrime2 | exact w524BasePrime3 | exact w524BasePrime7 | exact w524BasePrime11 | exact w524BasePrime9067
  · decide +kernel
theorem w524PrimeP : w524P.Prime := w524BasePrime12566863
theorem w524PrimeQ : w524Q.Prime :=
  companion_pair_pocklington w524P 471 w524Q w524N 4 11112 w524PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w524Window : intervalExcluded (w524Q+1) w524U :=
  prime_power_adjacent_window_both w524Q 0 w524P 470 w524Q w524U 2 16
    w524PrimeQ w524PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w524Complete : intervalExcluded 2 w524U :=
  intervalExcluded_join _ _ _ _ w523Complete w524Window (by decide +kernel)
theorem gap_at_least_three_w524 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w524U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w524Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w524PrimeQ
#print axioms w524Window
#print axioms gap_at_least_three_w524
end Erdos287
