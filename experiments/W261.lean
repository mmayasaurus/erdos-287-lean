module
public import W260
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w261P : Nat := 27161404619
def w261H : Nat := w261P^316
def w261N : Nat := 2*w261H
def w261Q : Nat := w261N-1
def w261U : Nat := 13590*(w261Q/5000)
private theorem w261BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w261BasePrime599 : Nat.Prime 599 := by norm_num
private theorem w261BasePrime1319 : Nat.Prime 1319 := by norm_num
private theorem w261BasePrime17189 : Nat.Prime 17189 := by norm_num
private theorem w261BasePrime27161404619 : Nat.Prime 27161404619 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(599,1),(1319,1),(17189,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w261BasePrime2 | exact w261BasePrime599 | exact w261BasePrime1319 | exact w261BasePrime17189
  · decide +kernel
theorem w261PrimeP : w261P.Prime := w261BasePrime27161404619
theorem w261PrimeQ : w261Q.Prime :=
  companion_pair_pocklington w261P 316 w261Q w261N 11 10955 w261PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w261Window : intervalExcluded (w261Q+1) w261U :=
  prime_power_adjacent_window_both w261Q 0 w261P 315 w261Q w261U 2 5
    w261PrimeQ w261PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w261Complete : intervalExcluded 2 w261U :=
  intervalExcluded_join _ _ _ _ w260Complete w261Window (by decide +kernel)
theorem gap_at_least_three_w261 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w261U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w261Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w261PrimeQ
#print axioms w261Window
#print axioms gap_at_least_three_w261
end Erdos287
