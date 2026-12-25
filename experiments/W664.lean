module
public import W663
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w664P : Nat := 8656253
def w664H : Nat := w664P^486
def w664N : Nat := 2*w664H
def w664Q : Nat := w664N-1
def w664U : Nat := 13590*(w664Q/5000)
private theorem w664BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w664BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w664BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w664BasePrime1741 : Nat.Prime 1741 := by norm_num
private theorem w664BasePrime8656253 : Nat.Prime 8656253 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(113,1),(1741,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w664BasePrime2 | exact w664BasePrime11 | exact w664BasePrime113 | exact w664BasePrime1741
  · decide +kernel
theorem w664PrimeP : w664P.Prime := w664BasePrime8656253
theorem w664PrimeQ : w664Q.Prime :=
  companion_pair_pocklington w664P 486 w664Q w664N 3 11203 w664PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w664Window : intervalExcluded (w664Q+1) w664U :=
  prime_power_adjacent_window_both w664Q 0 w664P 485 w664Q w664U 2 5
    w664PrimeQ w664PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w664Complete : intervalExcluded 2 w664U :=
  intervalExcluded_join _ _ _ _ w663Complete w664Window (by decide +kernel)
theorem gap_at_least_three_w664 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w664U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w664Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w664PrimeQ
#print axioms w664Window
#print axioms gap_at_least_three_w664
end Erdos287
