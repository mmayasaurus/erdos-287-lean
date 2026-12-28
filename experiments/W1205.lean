module
public import W1204
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1205P : Nat := 246076081
def w1205H : Nat := w1205P^414
def w1205N : Nat := 2*w1205H
def w1205Q : Nat := w1205N-1
def w1205U : Nat := 13590*(w1205Q/5000)
private theorem w1205BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1205BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1205BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1205BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1205BasePrime44579 : Nat.Prime 44579 := by norm_num
private theorem w1205BasePrime246076081 : Nat.Prime 246076081 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,4),(3,1),(5,1),(23,1),(44579,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1205BasePrime2 | exact w1205BasePrime3 | exact w1205BasePrime5 | exact w1205BasePrime23 | exact w1205BasePrime44579
  · decide +kernel
theorem w1205PrimeP : w1205P.Prime := w1205BasePrime246076081
theorem w1205PrimeQ : w1205Q.Prime :=
  companion_pair_pocklington w1205P 414 w1205Q w1205N 27 11543 w1205PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1205Window : intervalExcluded (w1205Q+1) w1205U :=
  prime_power_adjacent_window_both w1205Q 0 w1205P 413 w1205Q w1205U 2 5
    w1205PrimeQ w1205PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1205Complete : intervalExcluded 2 w1205U :=
  intervalExcluded_join _ _ _ _ w1204Complete w1205Window (by decide +kernel)
theorem gap_at_least_three_w1205 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1205U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1205Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1205PrimeQ
#print axioms w1205Window
#print axioms gap_at_least_three_w1205
end Erdos287
