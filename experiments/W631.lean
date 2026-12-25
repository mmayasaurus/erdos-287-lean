module
public import W630
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w631P : Nat := 10885481
def w631H : Nat := w631P^478
def w631N : Nat := 6*w631H
def w631Q : Nat := w631N+1
def w631U : Nat := 13590*(w631N/5000)
private theorem w631BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w631BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w631BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w631BasePrime14323 : Nat.Prime 14323 := by norm_num
private theorem w631BasePrime10885481 : Nat.Prime 10885481 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(19,1),(14323,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w631BasePrime2 | exact w631BasePrime5 | exact w631BasePrime19 | exact w631BasePrime14323
  · decide +kernel
theorem w631PrimeP : w631P.Prime := w631BasePrime10885481
theorem w631PrimeQ : w631Q.Prime :=
  prime_power_pocklington_fast w631P 478 w631Q 2 w631PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w631Window : intervalExcluded (w631N+1) w631U :=
  prime_power_adjacent_window w631P 477 w631Q w631N w631U 16 2
    w631PrimeP w631PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w631Complete : intervalExcluded 2 w631U :=
  intervalExcluded_join _ _ _ _ w630Complete w631Window (by decide +kernel)
theorem gap_at_least_three_w631 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w631U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w631Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w631PrimeQ
#print axioms w631Window
#print axioms gap_at_least_three_w631
end Erdos287
