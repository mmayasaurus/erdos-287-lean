module
public import W439
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w440P : Nat := 1357043
def w440H : Nat := w440P^543
def w440N : Nat := 4*w440H
def w440Q : Nat := w440N-1
def w440U : Nat := 13590*(w440Q/5000)
private theorem w440BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w440BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w440BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w440BasePrime239 : Nat.Prime 239 := by norm_num
private theorem w440BasePrime1357043 : Nat.Prime 1357043 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(167,1),(239,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w440BasePrime2 | exact w440BasePrime17 | exact w440BasePrime167 | exact w440BasePrime239
  · decide +kernel
theorem w440PrimeP : w440P.Prime := w440BasePrime1357043
theorem w440PrimeQ : w440Q.Prime :=
  companion_pair_pocklington w440P 543 w440Q w440N 3 11066 w440PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w440Window : intervalExcluded (w440Q+1) w440U :=
  prime_power_adjacent_window_both w440Q 0 w440P 542 w440Q w440U 2 10
    w440PrimeQ w440PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w440Complete : intervalExcluded 2 w440U :=
  intervalExcluded_join _ _ _ _ w439Complete w440Window (by decide +kernel)
theorem gap_at_least_three_w440 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w440U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w440Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w440PrimeQ
#print axioms w440Window
#print axioms gap_at_least_three_w440
end Erdos287
