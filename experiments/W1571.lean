module
public import W1570
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1571P : Nat := 278452931
def w1571H : Nat := w1571P^419
def w1571N : Nat := 4*w1571H
def w1571Q : Nat := w1571N-1
def w1571U : Nat := 13590*(w1571Q/5000)
private theorem w1571BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1571BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1571BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1571BasePrime1297 : Nat.Prime 1297 := by norm_num
private theorem w1571BasePrime3067 : Nat.Prime 3067 := by norm_num
private theorem w1571BasePrime278452931 : Nat.Prime 278452931 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(7,1),(1297,1),(3067,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1571BasePrime2 | exact w1571BasePrime5 | exact w1571BasePrime7 | exact w1571BasePrime1297 | exact w1571BasePrime3067
  · decide +kernel
theorem w1571PrimeP : w1571P.Prime := w1571BasePrime278452931
theorem w1571PrimeQ : w1571Q.Prime :=
  companion_pair_pocklington w1571P 419 w1571Q w1571N 3 11758 w1571PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1571Window : intervalExcluded (w1571Q+1) w1571U :=
  prime_power_adjacent_window_both w1571Q 0 w1571P 418 w1571Q w1571U 2 10
    w1571PrimeQ w1571PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1571Complete : intervalExcluded 2 w1571U :=
  intervalExcluded_join _ _ _ _ w1570Complete w1571Window (by decide +kernel)
theorem gap_at_least_three_w1571 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1571U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1571Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1571PrimeQ
#print axioms w1571Window
#print axioms gap_at_least_three_w1571
end Erdos287
