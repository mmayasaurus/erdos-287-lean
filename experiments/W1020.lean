module
public import W1019
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1020P : Nat := 295188931
def w1020H : Nat := w1020P^406
def w1020N : Nat := 2*w1020H
def w1020Q : Nat := w1020N-1
def w1020U : Nat := 13590*(w1020Q/5000)
private theorem w1020BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1020BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1020BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1020BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1020BasePrime79997 : Nat.Prime 79997 := by norm_num
private theorem w1020BasePrime295188931 : Nat.Prime 295188931 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,2),(5,1),(41,1),(79997,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1020BasePrime2 | exact w1020BasePrime3 | exact w1020BasePrime5 | exact w1020BasePrime41 | exact w1020BasePrime79997
  · decide +kernel
theorem w1020PrimeP : w1020P.Prime := w1020BasePrime295188931
theorem w1020PrimeQ : w1020Q.Prime :=
  companion_pair_pocklington w1020P 406 w1020Q w1020N 5 11426 w1020PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1020Window : intervalExcluded (w1020Q+1) w1020U :=
  prime_power_adjacent_window_both w1020Q 0 w1020P 405 w1020Q w1020U 2 5
    w1020PrimeQ w1020PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1020Complete : intervalExcluded 2 w1020U :=
  intervalExcluded_join _ _ _ _ w1019Complete w1020Window (by decide +kernel)
theorem gap_at_least_three_w1020 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1020U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1020Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1020PrimeQ
#print axioms w1020Window
#print axioms gap_at_least_three_w1020
end Erdos287
