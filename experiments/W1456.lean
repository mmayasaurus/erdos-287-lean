module
public import W1455
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1456P : Nat := 151217863
def w1456H : Nat := w1456P^430
def w1456N : Nat := 4*w1456H
def w1456Q : Nat := w1456N+1
def w1456U : Nat := 13590*(w1456N/5000)
private theorem w1456BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1456BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1456BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1456BasePrime15443 : Nat.Prime 15443 := by norm_num
private theorem w1456BasePrime25202977 : Nat.Prime 25202977 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(17,1),(15443,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1456BasePrime2 | exact w1456BasePrime3 | exact w1456BasePrime17 | exact w1456BasePrime15443
  · decide +kernel
private theorem w1456BasePrime151217863 : Nat.Prime 151217863 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(25202977,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1456BasePrime2 | exact w1456BasePrime3 | exact w1456BasePrime25202977
  · decide +kernel
theorem w1456PrimeP : w1456P.Prime := w1456BasePrime151217863
theorem w1456PrimeQ : w1456Q.Prime :=
  prime_power_pocklington_fast w1456P 430 w1456Q 2 w1456PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1456Window : intervalExcluded (w1456N+1) w1456U :=
  prime_power_adjacent_window w1456P 429 w1456Q w1456N w1456U 10 2
    w1456PrimeP w1456PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1456Complete : intervalExcluded 2 w1456U :=
  intervalExcluded_join _ _ _ _ w1455Complete w1456Window (by decide +kernel)
theorem gap_at_least_three_w1456 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1456U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1456Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1456PrimeQ
#print axioms w1456Window
#print axioms gap_at_least_three_w1456
end Erdos287
