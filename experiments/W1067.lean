module
public import W1066
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1067P : Nat := 10820437
def w1067H : Nat := w1067P^490
def w1067N : Nat := 6*w1067H
def w1067Q : Nat := w1067N-1
def w1067U : Nat := 13590*(w1067Q/5000)
private theorem w1067BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1067BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1067BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1067BasePrime81973 : Nat.Prime 81973 := by norm_num
private theorem w1067BasePrime10820437 : Nat.Prime 10820437 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(81973,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1067BasePrime2 | exact w1067BasePrime3 | exact w1067BasePrime11 | exact w1067BasePrime81973
  · decide +kernel
theorem w1067PrimeP : w1067P.Prime := w1067BasePrime10820437
theorem w1067PrimeQ : w1067Q.Prime :=
  companion_pair_pocklington w1067P 490 w1067Q w1067N 3 11454 w1067PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1067Window : intervalExcluded (w1067Q+1) w1067U :=
  prime_power_adjacent_window_both w1067Q 0 w1067P 489 w1067Q w1067U 2 16
    w1067PrimeQ w1067PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1067Complete : intervalExcluded 2 w1067U :=
  intervalExcluded_join _ _ _ _ w1066Complete w1067Window (by decide +kernel)
theorem gap_at_least_three_w1067 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1067U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1067Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1067PrimeQ
#print axioms w1067Window
#print axioms gap_at_least_three_w1067
end Erdos287
