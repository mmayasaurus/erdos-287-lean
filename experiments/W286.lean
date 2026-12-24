module
public import W285
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w286P : Nat := 349630881317
def w286H : Nat := w286P^286
def w286N : Nat := 6*w286H
def w286Q : Nat := w286N-1
def w286U : Nat := 13590*(w286Q/5000)
private theorem w286BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w286BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w286BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w286BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w286BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w286BasePrime283 : Nat.Prime 283 := by norm_num
private theorem w286BasePrime1429 : Nat.Prime 1429 := by norm_num
private theorem w286BasePrime536243683 : Nat.Prime 536243683 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(13,1),(17,1),(283,1),(1429,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w286BasePrime2 | exact w286BasePrime3 | exact w286BasePrime13 | exact w286BasePrime17 | exact w286BasePrime283 | exact w286BasePrime1429
  · decide +kernel
private theorem w286BasePrime349630881317 : Nat.Prime 349630881317 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(163,1),(536243683,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w286BasePrime2 | exact w286BasePrime163 | exact w286BasePrime536243683
  · decide +kernel
theorem w286PrimeP : w286P.Prime := w286BasePrime349630881317
theorem w286PrimeQ : w286Q.Prime :=
  companion_pair_pocklington w286P 286 w286Q w286N 3 10971 w286PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w286Window : intervalExcluded (w286Q+1) w286U :=
  prime_power_adjacent_window_both w286Q 0 w286P 285 w286Q w286U 2 16
    w286PrimeQ w286PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w286Complete : intervalExcluded 2 w286U :=
  intervalExcluded_join _ _ _ _ w285Complete w286Window (by decide +kernel)
theorem gap_at_least_three_w286 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w286U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w286Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w286PrimeQ
#print axioms w286Window
#print axioms gap_at_least_three_w286
end Erdos287
