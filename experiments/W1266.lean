module
public import W1265
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1266P : Nat := 2038388145041
def w1266H : Nat := w1266P^283
def w1266N : Nat := 4*w1266H
def w1266Q : Nat := w1266N-1
def w1266U : Nat := 13590*(w1266Q/5000)
private theorem w1266BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1266BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1266BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1266BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1266BasePrime619 : Nat.Prime 619 := by norm_num
private theorem w1266BasePrime59743 : Nat.Prime 59743 := by norm_num
private theorem w1266BasePrime2038388145041 : Nat.Prime 2038388145041 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(5,1),(13,1),(53,1),(619,1),(59743,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1266BasePrime2 | exact w1266BasePrime5 | exact w1266BasePrime13 | exact w1266BasePrime53 | exact w1266BasePrime619 | exact w1266BasePrime59743
  · decide +kernel
theorem w1266PrimeP : w1266P.Prime := w1266BasePrime2038388145041
theorem w1266PrimeQ : w1266Q.Prime :=
  companion_pair_pocklington w1266P 283 w1266Q w1266N 3 11576 w1266PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1266Window : intervalExcluded (w1266Q+1) w1266U :=
  prime_power_adjacent_window_both w1266Q 0 w1266P 282 w1266Q w1266U 2 10
    w1266PrimeQ w1266PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1266Complete : intervalExcluded 2 w1266U :=
  intervalExcluded_join _ _ _ _ w1265Complete w1266Window (by decide +kernel)
theorem gap_at_least_three_w1266 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1266U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1266Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1266PrimeQ
#print axioms w1266Window
#print axioms gap_at_least_three_w1266
end Erdos287
