module
public import W651
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w652P : Nat := 92262433
def w652H : Nat := w652P^423
def w652N : Nat := 6*w652H
def w652Q : Nat := w652N-1
def w652U : Nat := 13590*(w652Q/5000)
private theorem w652BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w652BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w652BasePrime961067 : Nat.Prime 961067 := by norm_num
private theorem w652BasePrime92262433 : Nat.Prime 92262433 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,5),(3,1),(961067,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w652BasePrime2 | exact w652BasePrime3 | exact w652BasePrime961067
  · decide +kernel
theorem w652PrimeP : w652P.Prime := w652BasePrime92262433
theorem w652PrimeQ : w652Q.Prime :=
  companion_pair_pocklington w652P 423 w652Q w652N 4 11196 w652PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w652Window : intervalExcluded (w652Q+1) w652U :=
  prime_power_adjacent_window_both w652Q 0 w652P 422 w652Q w652U 2 16
    w652PrimeQ w652PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w652Complete : intervalExcluded 2 w652U :=
  intervalExcluded_join _ _ _ _ w651Complete w652Window (by decide +kernel)
theorem gap_at_least_three_w652 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w652U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w652Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w652PrimeQ
#print axioms w652Window
#print axioms gap_at_least_three_w652
end Erdos287
