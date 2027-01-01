module
public import W1472
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1473P : Nat := 598115783
def w1473H : Nat := w1473P^401
def w1473N : Nat := 2*w1473H
def w1473Q : Nat := w1473N+1
def w1473U : Nat := 13590*(w1473N/5000)
private theorem w1473BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1473BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1473BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1473BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1473BasePrime62213 : Nat.Prime 62213 := by norm_num
private theorem w1473BasePrime598115783 : Nat.Prime 598115783 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(19,1),(23,1),(62213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1473BasePrime2 | exact w1473BasePrime11 | exact w1473BasePrime19 | exact w1473BasePrime23 | exact w1473BasePrime62213
  · decide +kernel
theorem w1473PrimeP : w1473P.Prime := w1473BasePrime598115783
theorem w1473PrimeQ : w1473Q.Prime :=
  prime_power_pocklington_fast w1473P 401 w1473Q 2 w1473PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1473Window : intervalExcluded (w1473N+1) w1473U :=
  prime_power_adjacent_window w1473P 400 w1473Q w1473N w1473U 5 2
    w1473PrimeP w1473PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1473Complete : intervalExcluded 2 w1473U :=
  intervalExcluded_join _ _ _ _ w1472Complete w1473Window (by decide +kernel)
theorem gap_at_least_three_w1473 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1473U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1473Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1473PrimeQ
#print axioms w1473Window
#print axioms gap_at_least_three_w1473
end Erdos287
