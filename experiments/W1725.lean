module
public import W1724
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1725P : Nat := 3257713
def w1725H : Nat := w1725P^548
def w1725N : Nat := 2*w1725H
def w1725Q : Nat := w1725N-1
def w1725U : Nat := 13590*(w1725Q/5000)
private theorem w1725BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1725BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1725BasePrime7541 : Nat.Prime 7541 := by norm_num
private theorem w1725BasePrime3257713 : Nat.Prime 3257713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,3),(7541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1725BasePrime2 | exact w1725BasePrime3 | exact w1725BasePrime7541
  · decide +kernel
theorem w1725PrimeP : w1725P.Prime := w1725BasePrime3257713
theorem w1725PrimeQ : w1725Q.Prime :=
  companion_pair_pocklington w1725P 548 w1725Q w1725N 5 11859 w1725PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1725Window : intervalExcluded (w1725Q+1) w1725U :=
  prime_power_adjacent_window_both w1725Q 0 w1725P 547 w1725Q w1725U 2 5
    w1725PrimeQ w1725PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1725Complete : intervalExcluded 2 w1725U :=
  intervalExcluded_join _ _ _ _ w1724Complete w1725Window (by decide +kernel)
theorem gap_at_least_three_w1725 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1725U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1725Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1725PrimeQ
#print axioms w1725Window
#print axioms gap_at_least_three_w1725
end Erdos287
