module
public import W472
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w473P : Nat := 6033580027
def w473H : Nat := w473P^341
def w473N : Nat := 4*w473H
def w473Q : Nat := w473N+1
def w473U : Nat := 13590*(w473N/5000)
private theorem w473BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w473BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w473BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w473BasePrime211 : Nat.Prime 211 := by norm_num
private theorem w473BasePrime53549 : Nat.Prime 53549 := by norm_num
private theorem w473BasePrime6033580027 : Nat.Prime 6033580027 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(3,1),(89,1),(211,1),(53549,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w473BasePrime2 | exact w473BasePrime3 | exact w473BasePrime89 | exact w473BasePrime211 | exact w473BasePrime53549
  · decide +kernel
theorem w473PrimeP : w473P.Prime := w473BasePrime6033580027
theorem w473PrimeQ : w473Q.Prime :=
  prime_power_pocklington_fast w473P 341 w473Q 2 w473PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w473Window : intervalExcluded (w473N+1) w473U :=
  prime_power_adjacent_window w473P 340 w473Q w473N w473U 10 2
    w473PrimeP w473PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w473Complete : intervalExcluded 2 w473U :=
  intervalExcluded_join _ _ _ _ w472Complete w473Window (by decide +kernel)
theorem gap_at_least_three_w473 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w473U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w473Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w473PrimeQ
#print axioms w473Window
#print axioms gap_at_least_three_w473
end Erdos287
