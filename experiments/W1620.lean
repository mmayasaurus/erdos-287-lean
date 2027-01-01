module
public import W1619
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1620P : Nat := 388723987
def w1620H : Nat := w1620P^413
def w1620N : Nat := 4*w1620H
def w1620Q : Nat := w1620N+1
def w1620U : Nat := 13590*(w1620N/5000)
private theorem w1620BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1620BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1620BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1620BasePrime683 : Nat.Prime 683 := by norm_num
private theorem w1620BasePrime4517 : Nat.Prime 4517 := by norm_num
private theorem w1620BasePrime388723987 : Nat.Prime 388723987 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(7,1),(683,1),(4517,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1620BasePrime2 | exact w1620BasePrime3 | exact w1620BasePrime7 | exact w1620BasePrime683 | exact w1620BasePrime4517
  · decide +kernel
theorem w1620PrimeP : w1620P.Prime := w1620BasePrime388723987
theorem w1620PrimeQ : w1620Q.Prime :=
  prime_power_pocklington_fast w1620P 413 w1620Q 2 w1620PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1620Window : intervalExcluded (w1620N+1) w1620U :=
  prime_power_adjacent_window w1620P 412 w1620Q w1620N w1620U 10 2
    w1620PrimeP w1620PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1620Complete : intervalExcluded 2 w1620U :=
  intervalExcluded_join _ _ _ _ w1619Complete w1620Window (by decide +kernel)
theorem gap_at_least_three_w1620 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1620U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1620Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1620PrimeQ
#print axioms w1620Window
#print axioms gap_at_least_three_w1620
end Erdos287
