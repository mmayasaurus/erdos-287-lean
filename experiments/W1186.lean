module
public import W1185
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1186P : Nat := 552500059
def w1186H : Nat := w1186P^397
def w1186N : Nat := 4*w1186H
def w1186Q : Nat := w1186N+1
def w1186U : Nat := 13590*(w1186N/5000)
private theorem w1186BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1186BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1186BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1186BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1186BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1186BasePrime3709 : Nat.Prime 3709 := by norm_num
private theorem w1186BasePrime552500059 : Nat.Prime 552500059 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,1),(11,1),(37,1),(61,1),(3709,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1186BasePrime2 | exact w1186BasePrime3 | exact w1186BasePrime11 | exact w1186BasePrime37 | exact w1186BasePrime61 | exact w1186BasePrime3709
  · decide +kernel
theorem w1186PrimeP : w1186P.Prime := w1186BasePrime552500059
theorem w1186PrimeQ : w1186Q.Prime :=
  prime_power_pocklington_fast w1186P 397 w1186Q 2 w1186PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1186Window : intervalExcluded (w1186N+1) w1186U :=
  prime_power_adjacent_window w1186P 396 w1186Q w1186N w1186U 10 2
    w1186PrimeP w1186PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1186Complete : intervalExcluded 2 w1186U :=
  intervalExcluded_join _ _ _ _ w1185Complete w1186Window (by decide +kernel)
theorem gap_at_least_three_w1186 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1186U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1186Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1186PrimeQ
#print axioms w1186Window
#print axioms gap_at_least_three_w1186
end Erdos287
