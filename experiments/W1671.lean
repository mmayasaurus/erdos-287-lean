module
public import W1670
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1671P : Nat := 232451404067
def w1671H : Nat := w1671P^313
def w1671N : Nat := 6*w1671H
def w1671Q : Nat := w1671N-1
def w1671U : Nat := 13590*(w1671Q/5000)
private theorem w1671BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1671BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1671BasePrime3011 : Nat.Prime 3011 := by norm_num
private theorem w1671BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1671BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1671BasePrime467 : Nat.Prime 467 := by norm_num
private theorem w1671BasePrime2757169 : Nat.Prime 2757169 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,4),(3,2),(41,1),(467,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1671BasePrime2 | exact w1671BasePrime3 | exact w1671BasePrime41 | exact w1671BasePrime467
  · decide +kernel
private theorem w1671BasePrime16603671719 : Nat.Prime 16603671719 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(3011,1),(2757169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1671BasePrime2 | exact w1671BasePrime3011 | exact w1671BasePrime2757169
  · decide +kernel
private theorem w1671BasePrime232451404067 : Nat.Prime 232451404067 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(16603671719,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1671BasePrime2 | exact w1671BasePrime7 | exact w1671BasePrime16603671719
  · decide +kernel
theorem w1671PrimeP : w1671P.Prime := w1671BasePrime232451404067
theorem w1671PrimeQ : w1671Q.Prime :=
  companion_pair_pocklington w1671P 313 w1671Q w1671N 4 11822 w1671PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1671Window : intervalExcluded (w1671Q+1) w1671U :=
  prime_power_adjacent_window_both w1671Q 0 w1671P 312 w1671Q w1671U 2 16
    w1671PrimeQ w1671PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1671Complete : intervalExcluded 2 w1671U :=
  intervalExcluded_join _ _ _ _ w1670Complete w1671Window (by decide +kernel)
theorem gap_at_least_three_w1671 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1671U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1671Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1671PrimeQ
#print axioms w1671Window
#print axioms gap_at_least_three_w1671
end Erdos287
