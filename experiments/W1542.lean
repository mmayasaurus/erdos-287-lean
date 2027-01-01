module
public import W1541
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1542P : Nat := 7689719
def w1542H : Nat := w1542P^513
def w1542N : Nat := 6*w1542H
def w1542Q : Nat := w1542N-1
def w1542U : Nat := 13590*(w1542Q/5000)
private theorem w1542BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1542BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1542BasePrime202361 : Nat.Prime 202361 := by norm_num
private theorem w1542BasePrime7689719 : Nat.Prime 7689719 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(19,1),(202361,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1542BasePrime2 | exact w1542BasePrime19 | exact w1542BasePrime202361
  · decide +kernel
theorem w1542PrimeP : w1542P.Prime := w1542BasePrime7689719
theorem w1542PrimeQ : w1542Q.Prime :=
  companion_pair_pocklington w1542P 513 w1542Q w1542N 3 11739 w1542PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1542Window : intervalExcluded (w1542Q+1) w1542U :=
  prime_power_adjacent_window_both w1542Q 0 w1542P 512 w1542Q w1542U 2 16
    w1542PrimeQ w1542PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1542Complete : intervalExcluded 2 w1542U :=
  intervalExcluded_join _ _ _ _ w1541Complete w1542Window (by decide +kernel)
theorem gap_at_least_three_w1542 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1542U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1542Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1542PrimeQ
#print axioms w1542Window
#print axioms gap_at_least_three_w1542
end Erdos287
