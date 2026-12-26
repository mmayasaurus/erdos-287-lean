module
public import W847
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w848P : Nat := 61503427
def w848H : Nat := w848P^437
def w848N : Nat := 6*w848H
def w848Q : Nat := w848N+1
def w848U : Nat := 13590*(w848N/5000)
private theorem w848BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w848BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w848BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w848BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w848BasePrime2803 : Nat.Prime 2803 := by norm_num
private theorem w848BasePrime61503427 : Nat.Prime 61503427 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(23,1),(53,1),(2803,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w848BasePrime2 | exact w848BasePrime3 | exact w848BasePrime23 | exact w848BasePrime53 | exact w848BasePrime2803
  · decide +kernel
theorem w848PrimeP : w848P.Prime := w848BasePrime61503427
theorem w848PrimeQ : w848Q.Prime :=
  prime_power_pocklington_fast w848P 437 w848Q 2 w848PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w848Window : intervalExcluded (w848N+1) w848U :=
  prime_power_adjacent_window w848P 436 w848Q w848N w848U 16 2
    w848PrimeP w848PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w848Complete : intervalExcluded 2 w848U :=
  intervalExcluded_join _ _ _ _ w847Complete w848Window (by decide +kernel)
theorem gap_at_least_three_w848 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w848U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w848Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w848PrimeQ
#print axioms w848Window
#print axioms gap_at_least_three_w848
end Erdos287
