module
public import W1473
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1474P : Nat := 811032283
def w1474H : Nat := w1474P^395
def w1474N : Nat := 6*w1474H
def w1474Q : Nat := w1474N+1
def w1474U : Nat := 13590*(w1474N/5000)
private theorem w1474BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1474BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1474BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1474BasePrime958667 : Nat.Prime 958667 := by norm_num
private theorem w1474BasePrime811032283 : Nat.Prime 811032283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(47,1),(958667,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1474BasePrime2 | exact w1474BasePrime3 | exact w1474BasePrime47 | exact w1474BasePrime958667
  · decide +kernel
theorem w1474PrimeP : w1474P.Prime := w1474BasePrime811032283
theorem w1474PrimeQ : w1474Q.Prime :=
  prime_power_pocklington_fast w1474P 395 w1474Q 2 w1474PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1474Window : intervalExcluded (w1474N+1) w1474U :=
  prime_power_adjacent_window w1474P 394 w1474Q w1474N w1474U 16 2
    w1474PrimeP w1474PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1474Complete : intervalExcluded 2 w1474U :=
  intervalExcluded_join _ _ _ _ w1473Complete w1474Window (by decide +kernel)
theorem gap_at_least_three_w1474 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1474U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1474Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1474PrimeQ
#print axioms w1474Window
#print axioms gap_at_least_three_w1474
end Erdos287
