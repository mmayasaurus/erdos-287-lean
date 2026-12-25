module
public import W535
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w536P : Nat := 1347527
def w536H : Nat := w536P^546
def w536N : Nat := 2*w536H
def w536Q : Nat := w536N-1
def w536U : Nat := 13590*(w536Q/5000)
private theorem w536BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w536BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w536BasePrime3491 : Nat.Prime 3491 := by norm_num
private theorem w536BasePrime1347527 : Nat.Prime 1347527 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(193,1),(3491,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w536BasePrime2 | exact w536BasePrime193 | exact w536BasePrime3491
  · decide +kernel
theorem w536PrimeP : w536P.Prime := w536BasePrime1347527
theorem w536PrimeQ : w536Q.Prime :=
  companion_pair_pocklington w536P 546 w536Q w536N 3 11120 w536PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w536Window : intervalExcluded (w536Q+1) w536U :=
  prime_power_adjacent_window_both w536Q 0 w536P 545 w536Q w536U 2 5
    w536PrimeQ w536PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w536Complete : intervalExcluded 2 w536U :=
  intervalExcluded_join _ _ _ _ w535Complete w536Window (by decide +kernel)
theorem gap_at_least_three_w536 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w536U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w536Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w536PrimeQ
#print axioms w536Window
#print axioms gap_at_least_three_w536
end Erdos287
