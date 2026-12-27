module
public import W891
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w892P : Nat := 1141156046339
def w892H : Nat := w892P^283
def w892N : Nat := 10*w892H
def w892Q : Nat := w892N-1
def w892U : Nat := 13590*(w892Q/5000)
private theorem w892BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w892BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w892BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w892BasePrime43543 : Nat.Prime 43543 := by norm_num
private theorem w892BasePrime170179 : Nat.Prime 170179 := by norm_num
private theorem w892BasePrime1141156046339 : Nat.Prime 1141156046339 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(11,1),(43543,1),(170179,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w892BasePrime2 | exact w892BasePrime7 | exact w892BasePrime11 | exact w892BasePrime43543 | exact w892BasePrime170179
  · decide +kernel
theorem w892PrimeP : w892P.Prime := w892BasePrime1141156046339
theorem w892PrimeQ : w892Q.Prime :=
  companion_pair_pocklington w892P 283 w892Q w892N 6 11340 w892PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w892Window : intervalExcluded (w892Q+1) w892U :=
  prime_power_adjacent_window_both w892Q 0 w892P 282 w892Q w892U 2 27
    w892PrimeQ w892PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w892Complete : intervalExcluded 2 w892U :=
  intervalExcluded_join _ _ _ _ w891Complete w892Window (by decide +kernel)
theorem gap_at_least_three_w892 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w892U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w892Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w892PrimeQ
#print axioms w892Window
#print axioms gap_at_least_three_w892
end Erdos287
