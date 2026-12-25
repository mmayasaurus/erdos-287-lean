module
public import W676
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w677P : Nat := 24979649
def w677H : Nat := w677P^456
def w677N : Nat := 2*w677H
def w677Q : Nat := w677N-1
def w677U : Nat := 13590*(w677Q/5000)
private theorem w677BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w677BasePrime390307 : Nat.Prime 390307 := by norm_num
private theorem w677BasePrime24979649 : Nat.Prime 24979649 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(390307,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w677BasePrime2 | exact w677BasePrime390307
  · decide +kernel
theorem w677PrimeP : w677P.Prime := w677BasePrime24979649
theorem w677PrimeQ : w677Q.Prime :=
  companion_pair_pocklington w677P 456 w677Q w677N 9 11208 w677PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w677Window : intervalExcluded (w677Q+1) w677U :=
  prime_power_adjacent_window_both w677Q 0 w677P 455 w677Q w677U 2 5
    w677PrimeQ w677PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w677Complete : intervalExcluded 2 w677U :=
  intervalExcluded_join _ _ _ _ w676Complete w677Window (by decide +kernel)
theorem gap_at_least_three_w677 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w677U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w677Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w677PrimeQ
#print axioms w677Window
#print axioms gap_at_least_three_w677
end Erdos287
