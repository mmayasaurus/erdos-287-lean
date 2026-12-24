module
public import W239
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w240P : Nat := 7983383
def w240H : Nat := w240P^477
def w240N : Nat := 2*w240H
def w240Q : Nat := w240N+1
def w240U : Nat := 13590*(w240N/5000)
private theorem w240BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w240BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w240BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w240BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w240BasePrime269 : Nat.Prime 269 := by norm_num
private theorem w240BasePrime7983383 : Nat.Prime 7983383 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(11,1),(19,1),(71,1),(269,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w240BasePrime2 | exact w240BasePrime11 | exact w240BasePrime19 | exact w240BasePrime71 | exact w240BasePrime269
  · decide +kernel
theorem w240PrimeP : w240P.Prime := w240BasePrime7983383
theorem w240PrimeQ : w240Q.Prime :=
  prime_power_pocklington_fast w240P 477 w240Q 2 w240PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w240Window : intervalExcluded (w240N+1) w240U :=
  prime_power_adjacent_window w240P 476 w240Q w240N w240U 5 2
    w240PrimeP w240PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w240Complete : intervalExcluded 2 w240U :=
  intervalExcluded_join _ _ _ _ w239Complete w240Window (by decide +kernel)
theorem gap_at_least_three_w240 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w240U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w240Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w240PrimeQ
#print axioms w240Window
#print axioms gap_at_least_three_w240
end Erdos287
