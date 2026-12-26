module
public import W690
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w691P : Nat := 5352270863
def w691H : Nat := w691P^347
def w691N : Nat := 8*w691H
def w691Q : Nat := w691N+1
def w691U : Nat := 13590*(w691N/5000)
private theorem w691BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w691BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w691BasePrime2017 : Nat.Prime 2017 := by norm_num
private theorem w691BasePrime132679 : Nat.Prime 132679 := by norm_num
private theorem w691BasePrime2676135431 : Nat.Prime 2676135431 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,1),(5,1),(2017,1),(132679,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w691BasePrime2 | exact w691BasePrime5 | exact w691BasePrime2017 | exact w691BasePrime132679
  · decide +kernel
private theorem w691BasePrime5352270863 : Nat.Prime 5352270863 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(2676135431,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w691BasePrime2 | exact w691BasePrime2676135431
  · decide +kernel
theorem w691PrimeP : w691P.Prime := w691BasePrime5352270863
theorem w691PrimeQ : w691Q.Prime :=
  prime_power_pocklington_fast w691P 347 w691Q 2 w691PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w691Window : intervalExcluded (w691N+1) w691U :=
  prime_power_adjacent_window w691P 346 w691Q w691N w691U 21 2
    w691PrimeP w691PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w691Complete : intervalExcluded 2 w691U :=
  intervalExcluded_join _ _ _ _ w690Complete w691Window (by decide +kernel)
theorem gap_at_least_three_w691 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w691U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w691Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w691PrimeQ
#print axioms w691Window
#print axioms gap_at_least_three_w691
end Erdos287
