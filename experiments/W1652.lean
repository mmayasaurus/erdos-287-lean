module
public import W1651
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1652P : Nat := 76729050154153
def w1652H : Nat := w1652P^256
def w1652N : Nat := 2*w1652H
def w1652Q : Nat := w1652N-1
def w1652U : Nat := 13590*(w1652Q/5000)
private theorem w1652BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1652BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1652BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1652BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1652BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1652BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w1652BasePrime4937 : Nat.Prime 4937 := by norm_num
private theorem w1652BasePrime442374949 : Nat.Prime 442374949 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,2),(19,1),(131,1),(4937,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1652BasePrime2 | exact w1652BasePrime3 | exact w1652BasePrime19 | exact w1652BasePrime131 | exact w1652BasePrime4937
  · decide +kernel
private theorem w1652BasePrime76729050154153 : Nat.Prime 76729050154153 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,3),(11,1),(73,1),(442374949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1652BasePrime2 | exact w1652BasePrime3 | exact w1652BasePrime11 | exact w1652BasePrime73 | exact w1652BasePrime442374949
  · decide +kernel
theorem w1652PrimeP : w1652P.Prime := w1652BasePrime76729050154153
theorem w1652PrimeQ : w1652Q.Prime :=
  companion_pair_pocklington w1652P 256 w1652Q w1652N 5 11810 w1652PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1652Window : intervalExcluded (w1652Q+1) w1652U :=
  prime_power_adjacent_window_both w1652Q 0 w1652P 255 w1652Q w1652U 2 5
    w1652PrimeQ w1652PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1652Complete : intervalExcluded 2 w1652U :=
  intervalExcluded_join _ _ _ _ w1651Complete w1652Window (by decide +kernel)
theorem gap_at_least_three_w1652 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1652U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1652Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1652PrimeQ
#print axioms w1652Window
#print axioms gap_at_least_three_w1652
end Erdos287
