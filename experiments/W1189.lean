module
public import W1188
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1189P : Nat := 4097189
def w1189H : Nat := w1189P^525
def w1189N : Nat := 2*w1189H
def w1189Q : Nat := w1189N+1
def w1189U : Nat := 13590*(w1189N/5000)
private theorem w1189BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1189BasePrime367 : Nat.Prime 367 := by norm_num
private theorem w1189BasePrime2791 : Nat.Prime 2791 := by norm_num
private theorem w1189BasePrime4097189 : Nat.Prime 4097189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(367,1),(2791,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1189BasePrime2 | exact w1189BasePrime367 | exact w1189BasePrime2791
  · decide +kernel
theorem w1189PrimeP : w1189P.Prime := w1189BasePrime4097189
theorem w1189PrimeQ : w1189Q.Prime :=
  prime_power_pocklington_fast w1189P 525 w1189Q 2 w1189PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1189Window : intervalExcluded (w1189N+1) w1189U :=
  prime_power_adjacent_window w1189P 524 w1189Q w1189N w1189U 5 2
    w1189PrimeP w1189PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1189Complete : intervalExcluded 2 w1189U :=
  intervalExcluded_join _ _ _ _ w1188Complete w1189Window (by decide +kernel)
theorem gap_at_least_three_w1189 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1189U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1189Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1189PrimeQ
#print axioms w1189Window
#print axioms gap_at_least_three_w1189
end Erdos287
