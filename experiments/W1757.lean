module
public import W1756
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1757P : Nat := 34911935917
def w1757H : Nat := w1757P^339
def w1757N : Nat := 4*w1757H
def w1757Q : Nat := w1757N+1
def w1757U : Nat := 13590*(w1757N/5000)
private theorem w1757BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1757BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1757BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1757BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1757BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1757BasePrime34897 : Nat.Prime 34897 := by norm_num
private theorem w1757BasePrime34911935917 : Nat.Prime 34911935917 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,2),(13,1),(53,1),(34897,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1757BasePrime2 | exact w1757BasePrime3 | exact w1757BasePrime11 | exact w1757BasePrime13 | exact w1757BasePrime53 | exact w1757BasePrime34897
  · decide +kernel
theorem w1757PrimeP : w1757P.Prime := w1757BasePrime34911935917
theorem w1757PrimeQ : w1757Q.Prime :=
  prime_power_pocklington_fast w1757P 339 w1757Q 2 w1757PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1757Window : intervalExcluded (w1757N+1) w1757U :=
  prime_power_adjacent_window w1757P 338 w1757Q w1757N w1757U 10 2
    w1757PrimeP w1757PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1757Complete : intervalExcluded 2 w1757U :=
  intervalExcluded_join _ _ _ _ w1756Complete w1757Window (by decide +kernel)
theorem gap_at_least_three_w1757 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1757U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1757Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1757PrimeQ
#print axioms w1757Window
#print axioms gap_at_least_three_w1757
end Erdos287
