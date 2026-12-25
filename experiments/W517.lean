module
public import W516
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w517P : Nat := 4558069
def w517H : Nat := w517P^502
def w517N : Nat := 2*w517H
def w517Q : Nat := w517N-1
def w517U : Nat := 13590*(w517Q/5000)
private theorem w517BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w517BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w517BasePrime126613 : Nat.Prime 126613 := by norm_num
private theorem w517BasePrime4558069 : Nat.Prime 4558069 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(126613,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w517BasePrime2 | exact w517BasePrime3 | exact w517BasePrime126613
  · decide +kernel
theorem w517PrimeP : w517P.Prime := w517BasePrime4558069
theorem w517PrimeQ : w517Q.Prime :=
  companion_pair_pocklington w517P 502 w517Q w517N 5 11107 w517PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w517Window : intervalExcluded (w517Q+1) w517U :=
  prime_power_adjacent_window_both w517Q 0 w517P 501 w517Q w517U 2 5
    w517PrimeQ w517PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w517Complete : intervalExcluded 2 w517U :=
  intervalExcluded_join _ _ _ _ w516Complete w517Window (by decide +kernel)
theorem gap_at_least_three_w517 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w517U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w517Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w517PrimeQ
#print axioms w517Window
#print axioms gap_at_least_three_w517
end Erdos287
