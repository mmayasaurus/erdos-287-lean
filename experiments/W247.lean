module
public import W246
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w247P : Nat := 24284879
def w247H : Nat := w247P^446
def w247N : Nat := 2*w247H
def w247Q : Nat := w247N-1
def w247U : Nat := 13590*(w247Q/5000)
private theorem w247BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w247BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w247BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w247BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w247BasePrime2131 : Nat.Prime 2131 := by norm_num
private theorem w247BasePrime12142439 : Nat.Prime 12142439 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(11,1),(37,1),(2131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w247BasePrime2 | exact w247BasePrime7 | exact w247BasePrime11 | exact w247BasePrime37 | exact w247BasePrime2131
  · decide +kernel
private theorem w247BasePrime24284879 : Nat.Prime 24284879 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(12142439,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w247BasePrime2 | exact w247BasePrime12142439
  · decide +kernel
theorem w247PrimeP : w247P.Prime := w247BasePrime24284879
theorem w247PrimeQ : w247Q.Prime :=
  companion_pair_pocklington w247P 446 w247Q w247N 5 10944 w247PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w247Window : intervalExcluded (w247Q+1) w247U :=
  prime_power_adjacent_window_both w247Q 0 w247P 445 w247Q w247U 2 5
    w247PrimeQ w247PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w247Complete : intervalExcluded 2 w247U :=
  intervalExcluded_join _ _ _ _ w246Complete w247Window (by decide +kernel)
theorem gap_at_least_three_w247 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w247U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w247Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w247PrimeQ
#print axioms w247Window
#print axioms gap_at_least_three_w247
end Erdos287
