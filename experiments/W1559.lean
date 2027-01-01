module
public import W1558
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1559P : Nat := 1165475807
def w1559H : Nat := w1559P^390
def w1559N : Nat := 6*w1559H
def w1559Q : Nat := w1559N-1
def w1559U : Nat := 13590*(w1559Q/5000)
private theorem w1559BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1559BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1559BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1559BasePrime229 : Nat.Prime 229 := by norm_num
private theorem w1559BasePrime3169 : Nat.Prime 3169 := by norm_num
private theorem w1559BasePrime1165475807 : Nat.Prime 1165475807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(73,1),(229,1),(3169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1559BasePrime2 | exact w1559BasePrime11 | exact w1559BasePrime73 | exact w1559BasePrime229 | exact w1559BasePrime3169
  · decide +kernel
theorem w1559PrimeP : w1559P.Prime := w1559BasePrime1165475807
theorem w1559PrimeQ : w1559Q.Prime :=
  companion_pair_pocklington w1559P 390 w1559Q w1559N 3 11750 w1559PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1559Window : intervalExcluded (w1559Q+1) w1559U :=
  prime_power_adjacent_window_both w1559Q 0 w1559P 389 w1559Q w1559U 2 16
    w1559PrimeQ w1559PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1559Complete : intervalExcluded 2 w1559U :=
  intervalExcluded_join _ _ _ _ w1558Complete w1559Window (by decide +kernel)
theorem gap_at_least_three_w1559 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1559U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1559Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1559PrimeQ
#print axioms w1559Window
#print axioms gap_at_least_three_w1559
end Erdos287
