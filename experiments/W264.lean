module
public import W263
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w264P : Nat := 92375519
def w264H : Nat := w264P^414
def w264N : Nat := 2*w264H
def w264Q : Nat := w264N-1
def w264U : Nat := 13590*(w264Q/5000)
private theorem w264BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w264BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w264BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w264BasePrime452821 : Nat.Prime 452821 := by norm_num
private theorem w264BasePrime2716927 : Nat.Prime 2716927 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(452821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w264BasePrime2 | exact w264BasePrime3 | exact w264BasePrime452821
  · decide +kernel
private theorem w264BasePrime92375519 : Nat.Prime 92375519 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(17,1),(2716927,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w264BasePrime2 | exact w264BasePrime17 | exact w264BasePrime2716927
  · decide +kernel
theorem w264PrimeP : w264P.Prime := w264BasePrime92375519
theorem w264PrimeQ : w264Q.Prime :=
  companion_pair_pocklington w264P 414 w264Q w264N 9 10957 w264PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w264Window : intervalExcluded (w264Q+1) w264U :=
  prime_power_adjacent_window_both w264Q 0 w264P 413 w264Q w264U 2 5
    w264PrimeQ w264PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w264Complete : intervalExcluded 2 w264U :=
  intervalExcluded_join _ _ _ _ w263Complete w264Window (by decide +kernel)
theorem gap_at_least_three_w264 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w264U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w264Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w264PrimeQ
#print axioms w264Window
#print axioms gap_at_least_three_w264
end Erdos287
