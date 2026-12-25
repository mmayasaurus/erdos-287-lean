module
public import W517
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w518P : Nat := 2332567
def w518H : Nat := w518P^525
def w518N : Nat := 2*w518H
def w518Q : Nat := w518N-1
def w518U : Nat := 13590*(w518Q/5000)
private theorem w518BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w518BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w518BasePrime129587 : Nat.Prime 129587 := by norm_num
private theorem w518BasePrime2332567 : Nat.Prime 2332567 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(129587,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w518BasePrime2 | exact w518BasePrime3 | exact w518BasePrime129587
  · decide +kernel
theorem w518PrimeP : w518P.Prime := w518BasePrime2332567
theorem w518PrimeQ : w518Q.Prime :=
  companion_pair_pocklington w518P 525 w518Q w518N 3 11108 w518PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w518Window : intervalExcluded (w518Q+1) w518U :=
  prime_power_adjacent_window_both w518Q 0 w518P 524 w518Q w518U 2 5
    w518PrimeQ w518PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w518Complete : intervalExcluded 2 w518U :=
  intervalExcluded_join _ _ _ _ w517Complete w518Window (by decide +kernel)
theorem gap_at_least_three_w518 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w518U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w518Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w518PrimeQ
#print axioms w518Window
#print axioms gap_at_least_three_w518
end Erdos287
