module
public import W808
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w809P : Nat := 329588564629
def w809H : Nat := w809P^295
def w809N : Nat := 2*w809H
def w809Q : Nat := w809N-1
def w809U : Nat := 13590*(w809Q/5000)
private theorem w809BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w809BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w809BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w809BasePrime367 : Nat.Prime 367 := by norm_num
private theorem w809BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w809BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w809BasePrime661 : Nat.Prime 661 := by norm_num
private theorem w809BasePrime2022661 : Nat.Prime 2022661 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5,1),(17,1),(661,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w809BasePrime2 | exact w809BasePrime3 | exact w809BasePrime5 | exact w809BasePrime17 | exact w809BasePrime661
  · decide +kernel
private theorem w809BasePrime329588564629 : Nat.Prime 329588564629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(37,1),(367,1),(2022661,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w809BasePrime2 | exact w809BasePrime3 | exact w809BasePrime37 | exact w809BasePrime367 | exact w809BasePrime2022661
  · decide +kernel
theorem w809PrimeP : w809P.Prime := w809BasePrime329588564629
theorem w809PrimeQ : w809Q.Prime :=
  companion_pair_pocklington w809P 295 w809Q w809N 3 11290 w809PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w809Window : intervalExcluded (w809Q+1) w809U :=
  prime_power_adjacent_window_both w809Q 0 w809P 294 w809Q w809U 2 5
    w809PrimeQ w809PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w809Complete : intervalExcluded 2 w809U :=
  intervalExcluded_join _ _ _ _ w808Complete w809Window (by decide +kernel)
theorem gap_at_least_three_w809 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w809U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w809Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w809PrimeQ
#print axioms w809Window
#print axioms gap_at_least_three_w809
end Erdos287
