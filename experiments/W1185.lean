module
public import W1184
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1185P : Nat := 9293443
def w1185H : Nat := w1185P^498
def w1185N : Nat := 6*w1185H
def w1185Q : Nat := w1185N-1
def w1185U : Nat := 13590*(w1185Q/5000)
private theorem w1185BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1185BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1185BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w1185BasePrime6427 : Nat.Prime 6427 := by norm_num
private theorem w1185BasePrime9293443 : Nat.Prime 9293443 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(241,1),(6427,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1185BasePrime2 | exact w1185BasePrime3 | exact w1185BasePrime241 | exact w1185BasePrime6427
  · decide +kernel
theorem w1185PrimeP : w1185P.Prime := w1185BasePrime9293443
theorem w1185PrimeQ : w1185Q.Prime :=
  companion_pair_pocklington w1185P 498 w1185Q w1185N 3 11532 w1185PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1185Window : intervalExcluded (w1185Q+1) w1185U :=
  prime_power_adjacent_window_both w1185Q 0 w1185P 497 w1185Q w1185U 2 16
    w1185PrimeQ w1185PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1185Complete : intervalExcluded 2 w1185U :=
  intervalExcluded_join _ _ _ _ w1184Complete w1185Window (by decide +kernel)
theorem gap_at_least_three_w1185 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1185U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1185Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1185PrimeQ
#print axioms w1185Window
#print axioms gap_at_least_three_w1185
end Erdos287
