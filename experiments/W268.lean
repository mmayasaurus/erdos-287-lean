module
public import W267
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w268P : Nat := 9387569
def w268H : Nat := w268P^473
def w268N : Nat := 6*w268H
def w268Q : Nat := w268N-1
def w268U : Nat := 13590*(w268Q/5000)
private theorem w268BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w268BasePrime586723 : Nat.Prime 586723 := by norm_num
private theorem w268BasePrime9387569 : Nat.Prime 9387569 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(586723,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w268BasePrime2 | exact w268BasePrime586723
  · decide +kernel
theorem w268PrimeP : w268P.Prime := w268BasePrime9387569
theorem w268PrimeQ : w268Q.Prime :=
  companion_pair_pocklington w268P 473 w268Q w268N 3 10960 w268PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w268Window : intervalExcluded (w268Q+1) w268U :=
  prime_power_adjacent_window_both w268Q 0 w268P 472 w268Q w268U 2 16
    w268PrimeQ w268PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w268Complete : intervalExcluded 2 w268U :=
  intervalExcluded_join _ _ _ _ w267Complete w268Window (by decide +kernel)
theorem gap_at_least_three_w268 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w268U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w268Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w268PrimeQ
#print axioms w268Window
#print axioms gap_at_least_three_w268
end Erdos287
