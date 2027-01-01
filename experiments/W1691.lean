module
public import W1690
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1691P : Nat := 12298295783
def w1691H : Nat := w1691P^353
def w1691N : Nat := 2*w1691H
def w1691Q : Nat := w1691N+1
def w1691U : Nat := 13590*(w1691N/5000)
private theorem w1691BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1691BasePrime211 : Nat.Prime 211 := by norm_num
private theorem w1691BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1691BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1691BasePrime14011 : Nat.Prime 14011 := by norm_num
private theorem w1691BasePrime29142881 : Nat.Prime 29142881 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(5,1),(13,1),(14011,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1691BasePrime2 | exact w1691BasePrime5 | exact w1691BasePrime13 | exact w1691BasePrime14011
  · decide +kernel
private theorem w1691BasePrime12298295783 : Nat.Prime 12298295783 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(211,1),(29142881,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1691BasePrime2 | exact w1691BasePrime211 | exact w1691BasePrime29142881
  · decide +kernel
theorem w1691PrimeP : w1691P.Prime := w1691BasePrime12298295783
theorem w1691PrimeQ : w1691Q.Prime :=
  prime_power_pocklington_fast w1691P 353 w1691Q 2 w1691PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1691Window : intervalExcluded (w1691N+1) w1691U :=
  prime_power_adjacent_window w1691P 352 w1691Q w1691N w1691U 5 2
    w1691PrimeP w1691PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1691Complete : intervalExcluded 2 w1691U :=
  intervalExcluded_join _ _ _ _ w1690Complete w1691Window (by decide +kernel)
theorem gap_at_least_three_w1691 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1691U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1691Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1691PrimeQ
#print axioms w1691Window
#print axioms gap_at_least_three_w1691
end Erdos287
