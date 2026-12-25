module
public import W599
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w600P : Nat := 226242529
def w600H : Nat := w600P^402
def w600N : Nat := 2*w600H
def w600Q : Nat := w600N-1
def w600U : Nat := 13590*(w600Q/5000)
private theorem w600BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w600BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w600BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w600BasePrime138629 : Nat.Prime 138629 := by norm_num
private theorem w600BasePrime226242529 : Nat.Prime 226242529 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=22) (factorization:=[(2,5),(3,1),(17,1),(138629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w600BasePrime2 | exact w600BasePrime3 | exact w600BasePrime17 | exact w600BasePrime138629
  · decide +kernel
theorem w600PrimeP : w600P.Prime := w600BasePrime226242529
theorem w600PrimeQ : w600Q.Prime :=
  companion_pair_pocklington w600P 402 w600Q w600N 17 11159 w600PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w600Window : intervalExcluded (w600Q+1) w600U :=
  prime_power_adjacent_window_both w600Q 0 w600P 401 w600Q w600U 2 5
    w600PrimeQ w600PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w600Complete : intervalExcluded 2 w600U :=
  intervalExcluded_join _ _ _ _ w599Complete w600Window (by decide +kernel)
theorem gap_at_least_three_w600 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w600U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w600Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w600PrimeQ
#print axioms w600Window
#print axioms gap_at_least_three_w600
end Erdos287
