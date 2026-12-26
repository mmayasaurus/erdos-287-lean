module
public import W850
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w851P : Nat := 11573953
def w851H : Nat := w851P^482
def w851N : Nat := 2*w851H
def w851Q : Nat := w851N-1
def w851U : Nat := 13590*(w851Q/5000)
private theorem w851BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w851BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w851BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w851BasePrime4637 : Nat.Prime 4637 := by norm_num
private theorem w851BasePrime11573953 : Nat.Prime 11573953 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,6),(3,1),(13,1),(4637,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w851BasePrime2 | exact w851BasePrime3 | exact w851BasePrime13 | exact w851BasePrime4637
  · decide +kernel
theorem w851PrimeP : w851P.Prime := w851BasePrime11573953
theorem w851PrimeQ : w851Q.Prime :=
  companion_pair_pocklington w851P 482 w851Q w851N 3 11312 w851PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w851Window : intervalExcluded (w851Q+1) w851U :=
  prime_power_adjacent_window_both w851Q 0 w851P 481 w851Q w851U 2 5
    w851PrimeQ w851PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w851Complete : intervalExcluded 2 w851U :=
  intervalExcluded_join _ _ _ _ w850Complete w851Window (by decide +kernel)
theorem gap_at_least_three_w851 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w851U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w851Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w851PrimeQ
#print axioms w851Window
#print axioms gap_at_least_three_w851
end Erdos287
