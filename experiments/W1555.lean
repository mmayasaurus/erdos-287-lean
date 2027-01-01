module
public import W1554
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1555P : Nat := 69784188581
def w1555H : Nat := w1555P^326
def w1555N : Nat := 8*w1555H
def w1555Q : Nat := w1555N-1
def w1555U : Nat := 13590*(w1555Q/5000)
private theorem w1555BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1555BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1555BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1555BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1555BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1555BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1555BasePrime14683 : Nat.Prime 14683 := by norm_num
private theorem w1555BasePrime85102669 : Nat.Prime 85102669 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(7,1),(23,1),(14683,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1555BasePrime2 | exact w1555BasePrime3 | exact w1555BasePrime7 | exact w1555BasePrime23 | exact w1555BasePrime14683
  · decide +kernel
private theorem w1555BasePrime69784188581 : Nat.Prime 69784188581 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(41,1),(85102669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1555BasePrime2 | exact w1555BasePrime5 | exact w1555BasePrime41 | exact w1555BasePrime85102669
  · decide +kernel
theorem w1555PrimeP : w1555P.Prime := w1555BasePrime69784188581
theorem w1555PrimeQ : w1555Q.Prime :=
  companion_pair_pocklington w1555P 326 w1555Q w1555N 3 11748 w1555PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1555Window : intervalExcluded (w1555Q+1) w1555U :=
  prime_power_adjacent_window_both w1555Q 0 w1555P 325 w1555Q w1555U 2 21
    w1555PrimeQ w1555PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1555Complete : intervalExcluded 2 w1555U :=
  intervalExcluded_join _ _ _ _ w1554Complete w1555Window (by decide +kernel)
theorem gap_at_least_three_w1555 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1555U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1555Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1555PrimeQ
#print axioms w1555Window
#print axioms gap_at_least_three_w1555
end Erdos287
