module
public import W784
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w785P : Nat := 12048703
def w785H : Nat := w785P^479
def w785N : Nat := 6*w785H
def w785Q : Nat := w785N+1
def w785U : Nat := 13590*(w785N/5000)
private theorem w785BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w785BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w785BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w785BasePrime37889 : Nat.Prime 37889 := by norm_num
private theorem w785BasePrime12048703 : Nat.Prime 12048703 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(53,1),(37889,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w785BasePrime2 | exact w785BasePrime3 | exact w785BasePrime53 | exact w785BasePrime37889
  · decide +kernel
theorem w785PrimeP : w785P.Prime := w785BasePrime12048703
theorem w785PrimeQ : w785Q.Prime :=
  prime_power_pocklington_fast w785P 479 w785Q 2 w785PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w785Window : intervalExcluded (w785N+1) w785U :=
  prime_power_adjacent_window w785P 478 w785Q w785N w785U 16 2
    w785PrimeP w785PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w785Complete : intervalExcluded 2 w785U :=
  intervalExcluded_join _ _ _ _ w784Complete w785Window (by decide +kernel)
theorem gap_at_least_three_w785 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w785U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w785Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w785PrimeQ
#print axioms w785Window
#print axioms gap_at_least_three_w785
end Erdos287
