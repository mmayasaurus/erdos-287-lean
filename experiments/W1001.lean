module
public import W1000
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1001P : Nat := 41186633
def w1001H : Nat := w1001P^451
def w1001N : Nat := 4*w1001H
def w1001Q : Nat := w1001N-1
def w1001U : Nat := 13590*(w1001Q/5000)
private theorem w1001BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1001BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1001BasePrime199 : Nat.Prime 199 := by norm_num
private theorem w1001BasePrime631 : Nat.Prime 631 := by norm_num
private theorem w1001BasePrime41186633 : Nat.Prime 41186633 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(41,1),(199,1),(631,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1001BasePrime2 | exact w1001BasePrime41 | exact w1001BasePrime199 | exact w1001BasePrime631
  · decide +kernel
theorem w1001PrimeP : w1001P.Prime := w1001BasePrime41186633
theorem w1001PrimeQ : w1001Q.Prime :=
  companion_pair_pocklington w1001P 451 w1001Q w1001N 3 11412 w1001PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1001Window : intervalExcluded (w1001Q+1) w1001U :=
  prime_power_adjacent_window_both w1001Q 0 w1001P 450 w1001Q w1001U 2 10
    w1001PrimeQ w1001PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1001Complete : intervalExcluded 2 w1001U :=
  intervalExcluded_join _ _ _ _ w1000Complete w1001Window (by decide +kernel)
theorem gap_at_least_three_w1001 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1001U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1001Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1001PrimeQ
#print axioms w1001Window
#print axioms gap_at_least_three_w1001
end Erdos287
