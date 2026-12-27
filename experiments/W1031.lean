module
public import W1030
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1031P : Nat := 20933947
def w1031H : Nat := w1031P^470
def w1031N : Nat := 2*w1031H
def w1031Q : Nat := w1031N-1
def w1031U : Nat := 13590*(w1031Q/5000)
private theorem w1031BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1031BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1031BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1031BasePrime105727 : Nat.Prime 105727 := by norm_num
private theorem w1031BasePrime20933947 : Nat.Prime 20933947 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(11,1),(105727,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1031BasePrime2 | exact w1031BasePrime3 | exact w1031BasePrime11 | exact w1031BasePrime105727
  · decide +kernel
theorem w1031PrimeP : w1031P.Prime := w1031BasePrime20933947
theorem w1031PrimeQ : w1031Q.Prime :=
  companion_pair_pocklington w1031P 470 w1031Q w1031N 3 11433 w1031PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1031Window : intervalExcluded (w1031Q+1) w1031U :=
  prime_power_adjacent_window_both w1031Q 0 w1031P 469 w1031Q w1031U 2 5
    w1031PrimeQ w1031PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1031Complete : intervalExcluded 2 w1031U :=
  intervalExcluded_join _ _ _ _ w1030Complete w1031Window (by decide +kernel)
theorem gap_at_least_three_w1031 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1031U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1031Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1031PrimeQ
#print axioms w1031Window
#print axioms gap_at_least_three_w1031
end Erdos287
