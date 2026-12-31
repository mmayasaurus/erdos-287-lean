module
public import W1408
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1409P : Nat := 84088567
def w1409H : Nat := w1409P^443
def w1409N : Nat := 6*w1409H
def w1409Q : Nat := w1409N+1
def w1409U : Nat := 13590*(w1409N/5000)
private theorem w1409BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1409BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1409BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1409BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1409BasePrime3463 : Nat.Prime 3463 := by norm_num
private theorem w1409BasePrime84088567 : Nat.Prime 84088567 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(19,1),(71,1),(3463,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1409BasePrime2 | exact w1409BasePrime3 | exact w1409BasePrime19 | exact w1409BasePrime71 | exact w1409BasePrime3463
  · decide +kernel
theorem w1409PrimeP : w1409P.Prime := w1409BasePrime84088567
theorem w1409PrimeQ : w1409Q.Prime :=
  prime_power_pocklington_fast w1409P 443 w1409Q 2 w1409PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1409Window : intervalExcluded (w1409N+1) w1409U :=
  prime_power_adjacent_window w1409P 442 w1409Q w1409N w1409U 16 2
    w1409PrimeP w1409PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1409Complete : intervalExcluded 2 w1409U :=
  intervalExcluded_join _ _ _ _ w1408Complete w1409Window (by decide +kernel)
theorem gap_at_least_three_w1409 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1409U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1409Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1409PrimeQ
#print axioms w1409Window
#print axioms gap_at_least_three_w1409
end Erdos287
