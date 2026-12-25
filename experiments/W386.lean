module
public import W385
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w386P : Nat := 84265477
def w386H : Nat := w386P^419
def w386N : Nat := 6*w386H
def w386Q : Nat := w386N+1
def w386U : Nat := 13590*(w386N/5000)
private theorem w386BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w386BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w386BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w386BasePrime12149 : Nat.Prime 12149 := by norm_num
private theorem w386BasePrime7022123 : Nat.Prime 7022123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,2),(12149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w386BasePrime2 | exact w386BasePrime17 | exact w386BasePrime12149
  · decide +kernel
private theorem w386BasePrime84265477 : Nat.Prime 84265477 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7022123,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w386BasePrime2 | exact w386BasePrime3 | exact w386BasePrime7022123
  · decide +kernel
theorem w386PrimeP : w386P.Prime := w386BasePrime84265477
theorem w386PrimeQ : w386Q.Prime :=
  prime_power_pocklington_fast w386P 419 w386Q 2 w386PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w386Window : intervalExcluded (w386N+1) w386U :=
  prime_power_adjacent_window w386P 418 w386Q w386N w386U 16 2
    w386PrimeP w386PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w386Complete : intervalExcluded 2 w386U :=
  intervalExcluded_join _ _ _ _ w385Complete w386Window (by decide +kernel)
theorem gap_at_least_three_w386 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w386U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w386Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w386PrimeQ
#print axioms w386Window
#print axioms gap_at_least_three_w386
end Erdos287
