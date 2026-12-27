module
public import W858
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w859P : Nat := 28125139907
def w859H : Nat := w859P^326
def w859N : Nat := 2*w859H
def w859Q : Nat := w859N-1
def w859U : Nat := 13590*(w859Q/5000)
private theorem w859BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w859BasePrime401 : Nat.Prime 401 := by norm_num
private theorem w859BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w859BasePrime243533 : Nat.Prime 243533 := by norm_num
private theorem w859BasePrime35068753 : Nat.Prime 35068753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,2),(243533,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w859BasePrime2 | exact w859BasePrime3 | exact w859BasePrime243533
  · decide +kernel
private theorem w859BasePrime28125139907 : Nat.Prime 28125139907 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(401,1),(35068753,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w859BasePrime2 | exact w859BasePrime401 | exact w859BasePrime35068753
  · decide +kernel
theorem w859PrimeP : w859P.Prime := w859BasePrime28125139907
theorem w859PrimeQ : w859Q.Prime :=
  companion_pair_pocklington w859P 326 w859Q w859N 3 11318 w859PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w859Window : intervalExcluded (w859Q+1) w859U :=
  prime_power_adjacent_window_both w859Q 0 w859P 325 w859Q w859U 2 5
    w859PrimeQ w859PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w859Complete : intervalExcluded 2 w859U :=
  intervalExcluded_join _ _ _ _ w858Complete w859Window (by decide +kernel)
theorem gap_at_least_three_w859 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w859U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w859Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w859PrimeQ
#print axioms w859Window
#print axioms gap_at_least_three_w859
end Erdos287
