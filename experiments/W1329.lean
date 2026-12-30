module
public import W1328
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1329P : Nat := 58221997
def w1329H : Nat := w1329P^450
def w1329N : Nat := 4*w1329H
def w1329Q : Nat := w1329N+1
def w1329U : Nat := 13590*(w1329N/5000)
private theorem w1329BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1329BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1329BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1329BasePrime99017 : Nat.Prime 99017 := by norm_num
private theorem w1329BasePrime58221997 : Nat.Prime 58221997 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,2),(99017,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1329BasePrime2 | exact w1329BasePrime3 | exact w1329BasePrime7 | exact w1329BasePrime99017
  · decide +kernel
theorem w1329PrimeP : w1329P.Prime := w1329BasePrime58221997
theorem w1329PrimeQ : w1329Q.Prime :=
  prime_power_pocklington_fast w1329P 450 w1329Q 2 w1329PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1329Window : intervalExcluded (w1329N+1) w1329U :=
  prime_power_adjacent_window w1329P 449 w1329Q w1329N w1329U 10 2
    w1329PrimeP w1329PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1329Complete : intervalExcluded 2 w1329U :=
  intervalExcluded_join _ _ _ _ w1328Complete w1329Window (by decide +kernel)
theorem gap_at_least_three_w1329 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1329U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1329Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1329PrimeQ
#print axioms w1329Window
#print axioms gap_at_least_three_w1329
end Erdos287
