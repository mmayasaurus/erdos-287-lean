module
public import W553
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w554P : Nat := 23548715797
def w554H : Nat := w554P^323
def w554N : Nat := 6*w554H
def w554Q : Nat := w554N-1
def w554U : Nat := 13590*(w554Q/5000)
private theorem w554BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w554BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w554BasePrime443 : Nat.Prime 443 := by norm_num
private theorem w554BasePrime761 : Nat.Prime 761 := by norm_num
private theorem w554BasePrime5821 : Nat.Prime 5821 := by norm_num
private theorem w554BasePrime23548715797 : Nat.Prime 23548715797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(443,1),(761,1),(5821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w554BasePrime2 | exact w554BasePrime3 | exact w554BasePrime443 | exact w554BasePrime761 | exact w554BasePrime5821
  · decide +kernel
theorem w554PrimeP : w554P.Prime := w554BasePrime23548715797
theorem w554PrimeQ : w554Q.Prime :=
  companion_pair_pocklington w554P 323 w554Q w554N 3 11133 w554PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w554Window : intervalExcluded (w554Q+1) w554U :=
  prime_power_adjacent_window_both w554Q 0 w554P 322 w554Q w554U 2 16
    w554PrimeQ w554PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w554Complete : intervalExcluded 2 w554U :=
  intervalExcluded_join _ _ _ _ w553Complete w554Window (by decide +kernel)
theorem gap_at_least_three_w554 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w554U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w554Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w554PrimeQ
#print axioms w554Window
#print axioms gap_at_least_three_w554
end Erdos287
