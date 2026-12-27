module
public import W932
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w933P : Nat := 15458981
def w933H : Nat := w933P^476
def w933N : Nat := 2*w933H
def w933Q : Nat := w933N-1
def w933U : Nat := 13590*(w933Q/5000)
private theorem w933BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w933BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w933BasePrime772949 : Nat.Prime 772949 := by norm_num
private theorem w933BasePrime15458981 : Nat.Prime 15458981 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(772949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w933BasePrime2 | exact w933BasePrime5 | exact w933BasePrime772949
  · decide +kernel
theorem w933PrimeP : w933P.Prime := w933BasePrime15458981
theorem w933PrimeQ : w933Q.Prime :=
  companion_pair_pocklington w933P 476 w933Q w933N 15 11370 w933PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w933Window : intervalExcluded (w933Q+1) w933U :=
  prime_power_adjacent_window_both w933Q 0 w933P 475 w933Q w933U 2 5
    w933PrimeQ w933PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w933Complete : intervalExcluded 2 w933U :=
  intervalExcluded_join _ _ _ _ w932Complete w933Window (by decide +kernel)
theorem gap_at_least_three_w933 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w933U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w933Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w933PrimeQ
#print axioms w933Window
#print axioms gap_at_least_three_w933
end Erdos287
