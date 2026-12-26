module
public import W801
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w802P : Nat := 25032389
def w802H : Nat := w802P^459
def w802N : Nat := 6*w802H
def w802Q : Nat := w802N-1
def w802U : Nat := 13590*(w802Q/5000)
private theorem w802BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w802BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w802BasePrime2833 : Nat.Prime 2833 := by norm_num
private theorem w802BasePrime25032389 : Nat.Prime 25032389 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(47,2),(2833,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w802BasePrime2 | exact w802BasePrime47 | exact w802BasePrime2833
  · decide +kernel
theorem w802PrimeP : w802P.Prime := w802BasePrime25032389
theorem w802PrimeQ : w802Q.Prime :=
  companion_pair_pocklington w802P 459 w802Q w802N 3 11285 w802PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w802Window : intervalExcluded (w802Q+1) w802U :=
  prime_power_adjacent_window_both w802Q 0 w802P 458 w802Q w802U 2 16
    w802PrimeQ w802PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w802Complete : intervalExcluded 2 w802U :=
  intervalExcluded_join _ _ _ _ w801Complete w802Window (by decide +kernel)
theorem gap_at_least_three_w802 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w802U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w802Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w802PrimeQ
#print axioms w802Window
#print axioms gap_at_least_three_w802
end Erdos287
