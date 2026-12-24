module
public import W252
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w253P : Nat := 8385971393
def w253H : Nat := w253P^332
def w253N : Nat := 8*w253H
def w253Q : Nat := w253N-1
def w253U : Nat := 13590*(w253Q/5000)
private theorem w253BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w253BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w253BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w253BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w253BasePrime1117 : Nat.Prime 1117 := by norm_num
private theorem w253BasePrime131030803 : Nat.Prime 131030803 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(7,3),(19,1),(1117,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w253BasePrime2 | exact w253BasePrime3 | exact w253BasePrime7 | exact w253BasePrime19 | exact w253BasePrime1117
  · decide +kernel
private theorem w253BasePrime8385971393 : Nat.Prime 8385971393 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(131030803,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w253BasePrime2 | exact w253BasePrime131030803
  · decide +kernel
theorem w253PrimeP : w253P.Prime := w253BasePrime8385971393
theorem w253PrimeQ : w253Q.Prime :=
  companion_pair_pocklington w253P 332 w253Q w253N 3 10949 w253PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w253Window : intervalExcluded (w253Q+1) w253U :=
  prime_power_adjacent_window_both w253Q 0 w253P 331 w253Q w253U 2 21
    w253PrimeQ w253PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w253Complete : intervalExcluded 2 w253U :=
  intervalExcluded_join _ _ _ _ w252Complete w253Window (by decide +kernel)
theorem gap_at_least_three_w253 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w253U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w253Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w253PrimeQ
#print axioms w253Window
#print axioms gap_at_least_three_w253
end Erdos287
