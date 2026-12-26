module
public import W710
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w711P : Nat := 42358044317
def w711H : Nat := w711P^318
def w711N : Nat := 4*w711H
def w711Q : Nat := w711N+1
def w711U : Nat := 13590*(w711N/5000)
private theorem w711BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w711BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w711BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w711BasePrime13399 : Nat.Prime 13399 := by norm_num
private theorem w711BasePrime42358044317 : Nat.Prime 42358044317 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(7,2),(127,2),(13399,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w711BasePrime2 | exact w711BasePrime7 | exact w711BasePrime127 | exact w711BasePrime13399
  · decide +kernel
theorem w711PrimeP : w711P.Prime := w711BasePrime42358044317
theorem w711PrimeQ : w711Q.Prime :=
  prime_power_pocklington_fast w711P 318 w711Q 2 w711PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w711Window : intervalExcluded (w711N+1) w711U :=
  prime_power_adjacent_window w711P 317 w711Q w711N w711U 10 2
    w711PrimeP w711PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w711Complete : intervalExcluded 2 w711U :=
  intervalExcluded_join _ _ _ _ w710Complete w711Window (by decide +kernel)
theorem gap_at_least_three_w711 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w711U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w711Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w711PrimeQ
#print axioms w711Window
#print axioms gap_at_least_three_w711
end Erdos287
