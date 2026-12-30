module
public import W1358
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1359P : Nat := 6768099931
def w1359H : Nat := w1359P^356
def w1359N : Nat := 8*w1359H
def w1359Q : Nat := w1359N-1
def w1359U : Nat := 13590*(w1359Q/5000)
private theorem w1359BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1359BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1359BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1359BasePrime8219 : Nat.Prime 8219 := by norm_num
private theorem w1359BasePrime27449 : Nat.Prime 27449 := by norm_num
private theorem w1359BasePrime6768099931 : Nat.Prime 6768099931 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(8219,1),(27449,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1359BasePrime2 | exact w1359BasePrime3 | exact w1359BasePrime5 | exact w1359BasePrime8219 | exact w1359BasePrime27449
  · decide +kernel
theorem w1359PrimeP : w1359P.Prime := w1359BasePrime6768099931
theorem w1359PrimeQ : w1359Q.Prime :=
  companion_pair_pocklington w1359P 356 w1359Q w1359N 3 11630 w1359PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1359Window : intervalExcluded (w1359Q+1) w1359U :=
  prime_power_adjacent_window_both w1359Q 0 w1359P 355 w1359Q w1359U 2 21
    w1359PrimeQ w1359PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1359Complete : intervalExcluded 2 w1359U :=
  intervalExcluded_join _ _ _ _ w1358Complete w1359Window (by decide +kernel)
theorem gap_at_least_three_w1359 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1359U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1359Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1359PrimeQ
#print axioms w1359Window
#print axioms gap_at_least_three_w1359
end Erdos287
