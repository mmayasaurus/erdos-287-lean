module
public import W1267
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1268P : Nat := 1029116233723
def w1268H : Nat := w1268P^290
def w1268N : Nat := 8*w1268H
def w1268Q : Nat := w1268N-1
def w1268U : Nat := 13590*(w1268Q/5000)
private theorem w1268BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1268BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1268BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1268BasePrime521 : Nat.Prime 521 := by norm_num
private theorem w1268BasePrime442489 : Nat.Prime 442489 := by norm_num
private theorem w1268BasePrime10619737 : Nat.Prime 10619737 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(442489,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1268BasePrime2 | exact w1268BasePrime3 | exact w1268BasePrime442489
  · decide +kernel
private theorem w1268BasePrime1029116233723 : Nat.Prime 1029116233723 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(31,1),(521,1),(10619737,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1268BasePrime2 | exact w1268BasePrime3 | exact w1268BasePrime31 | exact w1268BasePrime521 | exact w1268BasePrime10619737
  · decide +kernel
theorem w1268PrimeP : w1268P.Prime := w1268BasePrime1029116233723
theorem w1268PrimeQ : w1268Q.Prime :=
  companion_pair_pocklington w1268P 290 w1268Q w1268N 4 11577 w1268PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1268Window : intervalExcluded (w1268Q+1) w1268U :=
  prime_power_adjacent_window_both w1268Q 0 w1268P 289 w1268Q w1268U 2 21
    w1268PrimeQ w1268PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1268Complete : intervalExcluded 2 w1268U :=
  intervalExcluded_join _ _ _ _ w1267Complete w1268Window (by decide +kernel)
theorem gap_at_least_three_w1268 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1268U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1268Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1268PrimeQ
#print axioms w1268Window
#print axioms gap_at_least_three_w1268
end Erdos287
