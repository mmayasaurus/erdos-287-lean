module
public import W327
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w328P : Nat := 5506727
def w328H : Nat := w328P^491
def w328N : Nat := 6*w328H
def w328Q : Nat := w328N+1
def w328U : Nat := 13590*(w328N/5000)
private theorem w328BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w328BasePrime571 : Nat.Prime 571 := by norm_num
private theorem w328BasePrime2411 : Nat.Prime 2411 := by norm_num
private theorem w328BasePrime2753363 : Nat.Prime 2753363 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(571,1),(2411,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w328BasePrime2 | exact w328BasePrime571 | exact w328BasePrime2411
  · decide +kernel
private theorem w328BasePrime5506727 : Nat.Prime 5506727 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(2753363,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w328BasePrime2 | exact w328BasePrime2753363
  · decide +kernel
theorem w328PrimeP : w328P.Prime := w328BasePrime5506727
theorem w328PrimeQ : w328Q.Prime :=
  prime_power_pocklington_fast w328P 491 w328Q 2 w328PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w328Window : intervalExcluded (w328N+1) w328U :=
  prime_power_adjacent_window w328P 490 w328Q w328N w328U 16 2
    w328PrimeP w328PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w328Complete : intervalExcluded 2 w328U :=
  intervalExcluded_join _ _ _ _ w327Complete w328Window (by decide +kernel)
theorem gap_at_least_three_w328 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w328U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w328Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w328PrimeQ
#print axioms w328Window
#print axioms gap_at_least_three_w328
end Erdos287
