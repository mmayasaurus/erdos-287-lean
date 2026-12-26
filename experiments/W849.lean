module
public import W848
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w849P : Nat := 3139639
def w849H : Nat := w849P^524
def w849N : Nat := 2*w849H
def w849Q : Nat := w849N-1
def w849U : Nat := 13590*(w849Q/5000)
private theorem w849BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w849BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w849BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w849BasePrime22751 : Nat.Prime 22751 := by norm_num
private theorem w849BasePrime3139639 : Nat.Prime 3139639 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,1),(3,1),(23,1),(22751,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w849BasePrime2 | exact w849BasePrime3 | exact w849BasePrime23 | exact w849BasePrime22751
  · decide +kernel
theorem w849PrimeP : w849P.Prime := w849BasePrime3139639
theorem w849PrimeQ : w849Q.Prime :=
  companion_pair_pocklington w849P 524 w849Q w849N 9 11312 w849PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w849Window : intervalExcluded (w849Q+1) w849U :=
  prime_power_adjacent_window_both w849Q 0 w849P 523 w849Q w849U 2 5
    w849PrimeQ w849PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w849Complete : intervalExcluded 2 w849U :=
  intervalExcluded_join _ _ _ _ w848Complete w849Window (by decide +kernel)
theorem gap_at_least_three_w849 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w849U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w849Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w849PrimeQ
#print axioms w849Window
#print axioms gap_at_least_three_w849
end Erdos287
