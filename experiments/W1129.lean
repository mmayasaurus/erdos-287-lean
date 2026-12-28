module
public import W1128
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1129P : Nat := 95611485703
def w1129H : Nat := w1129P^315
def w1129N : Nat := 6*w1129H
def w1129Q : Nat := w1129N+1
def w1129U : Nat := 13590*(w1129N/5000)
private theorem w1129BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1129BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1129BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1129BasePrime787 : Nat.Prime 787 := by norm_num
private theorem w1129BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1129BasePrime10247 : Nat.Prime 10247 := by norm_num
private theorem w1129BasePrime1065689 : Nat.Prime 1065689 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(10247,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1129BasePrime2 | exact w1129BasePrime13 | exact w1129BasePrime10247
  · decide +kernel
private theorem w1129BasePrime95611485703 : Nat.Prime 95611485703 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(19,1),(787,1),(1065689,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1129BasePrime2 | exact w1129BasePrime3 | exact w1129BasePrime19 | exact w1129BasePrime787 | exact w1129BasePrime1065689
  · decide +kernel
theorem w1129PrimeP : w1129P.Prime := w1129BasePrime95611485703
theorem w1129PrimeQ : w1129Q.Prime :=
  prime_power_pocklington_fast w1129P 315 w1129Q 2 w1129PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1129Window : intervalExcluded (w1129N+1) w1129U :=
  prime_power_adjacent_window w1129P 314 w1129Q w1129N w1129U 16 2
    w1129PrimeP w1129PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1129Complete : intervalExcluded 2 w1129U :=
  intervalExcluded_join _ _ _ _ w1128Complete w1129Window (by decide +kernel)
theorem gap_at_least_three_w1129 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1129U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1129Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1129PrimeQ
#print axioms w1129Window
#print axioms gap_at_least_three_w1129
end Erdos287
