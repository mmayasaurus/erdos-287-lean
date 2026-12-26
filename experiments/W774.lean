module
public import W773
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w774P : Nat := 4849487
def w774H : Nat := w774P^507
def w774N : Nat := 6*w774H
def w774Q : Nat := w774N+1
def w774U : Nat := 13590*(w774N/5000)
private theorem w774BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w774BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w774BasePrime63809 : Nat.Prime 63809 := by norm_num
private theorem w774BasePrime2424743 : Nat.Prime 2424743 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(19,1),(63809,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w774BasePrime2 | exact w774BasePrime19 | exact w774BasePrime63809
  · decide +kernel
private theorem w774BasePrime4849487 : Nat.Prime 4849487 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(2424743,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w774BasePrime2 | exact w774BasePrime2424743
  · decide +kernel
theorem w774PrimeP : w774P.Prime := w774BasePrime4849487
theorem w774PrimeQ : w774Q.Prime :=
  prime_power_pocklington_fast w774P 507 w774Q 2 w774PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w774Window : intervalExcluded (w774N+1) w774U :=
  prime_power_adjacent_window w774P 506 w774Q w774N w774U 16 2
    w774PrimeP w774PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w774Complete : intervalExcluded 2 w774U :=
  intervalExcluded_join _ _ _ _ w773Complete w774Window (by decide +kernel)
theorem gap_at_least_three_w774 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w774U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w774Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w774PrimeQ
#print axioms w774Window
#print axioms gap_at_least_three_w774
end Erdos287
