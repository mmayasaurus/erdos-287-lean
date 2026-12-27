module
public import W882
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w883P : Nat := 764254343
def w883H : Nat := w883P^384
def w883N : Nat := 2*w883H
def w883Q : Nat := w883N-1
def w883U : Nat := 13590*(w883Q/5000)
private theorem w883BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w883BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w883BasePrime977 : Nat.Prime 977 := by norm_num
private theorem w883BasePrime13487 : Nat.Prime 13487 := by norm_num
private theorem w883BasePrime764254343 : Nat.Prime 764254343 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(29,1),(977,1),(13487,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w883BasePrime2 | exact w883BasePrime29 | exact w883BasePrime977 | exact w883BasePrime13487
  · decide +kernel
theorem w883PrimeP : w883P.Prime := w883BasePrime764254343
theorem w883PrimeQ : w883Q.Prime :=
  companion_pair_pocklington w883P 384 w883Q w883N 9 11334 w883PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w883Window : intervalExcluded (w883Q+1) w883U :=
  prime_power_adjacent_window_both w883Q 0 w883P 383 w883Q w883U 2 5
    w883PrimeQ w883PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w883Complete : intervalExcluded 2 w883U :=
  intervalExcluded_join _ _ _ _ w882Complete w883Window (by decide +kernel)
theorem gap_at_least_three_w883 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w883U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w883Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w883PrimeQ
#print axioms w883Window
#print axioms gap_at_least_three_w883
end Erdos287
