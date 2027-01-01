module
public import W1752
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1753P : Nat := 67622393123
def w1753H : Nat := w1753P^330
def w1753N : Nat := 2*w1753H
def w1753Q : Nat := w1753N-1
def w1753U : Nat := 13590*(w1753Q/5000)
private theorem w1753BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1753BasePrime39829 : Nat.Prime 39829 := by norm_num
private theorem w1753BasePrime848909 : Nat.Prime 848909 := by norm_num
private theorem w1753BasePrime67622393123 : Nat.Prime 67622393123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(39829,1),(848909,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1753BasePrime2 | exact w1753BasePrime39829 | exact w1753BasePrime848909
  · decide +kernel
theorem w1753PrimeP : w1753P.Prime := w1753BasePrime67622393123
theorem w1753PrimeQ : w1753Q.Prime :=
  companion_pair_pocklington w1753P 330 w1753Q w1753N 3 11875 w1753PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1753Window : intervalExcluded (w1753Q+1) w1753U :=
  prime_power_adjacent_window_both w1753Q 0 w1753P 329 w1753Q w1753U 2 5
    w1753PrimeQ w1753PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1753Complete : intervalExcluded 2 w1753U :=
  intervalExcluded_join _ _ _ _ w1752Complete w1753Window (by decide +kernel)
theorem gap_at_least_three_w1753 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1753U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1753Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1753PrimeQ
#print axioms w1753Window
#print axioms gap_at_least_three_w1753
end Erdos287
