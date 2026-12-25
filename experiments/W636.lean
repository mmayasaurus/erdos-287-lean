module
public import W635
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w636P : Nat := 17885167
def w636H : Nat := w636P^464
def w636N : Nat := 2*w636H
def w636Q : Nat := w636N-1
def w636U : Nat := 13590*(w636Q/5000)
private theorem w636BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w636BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w636BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w636BasePrime467 : Nat.Prime 467 := by norm_num
private theorem w636BasePrime491 : Nat.Prime 491 := by norm_num
private theorem w636BasePrime17885167 : Nat.Prime 17885167 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13,1),(467,1),(491,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w636BasePrime2 | exact w636BasePrime3 | exact w636BasePrime13 | exact w636BasePrime467 | exact w636BasePrime491
  · decide +kernel
theorem w636PrimeP : w636P.Prime := w636BasePrime17885167
theorem w636PrimeQ : w636Q.Prime :=
  companion_pair_pocklington w636P 464 w636Q w636N 9 11181 w636PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w636Window : intervalExcluded (w636Q+1) w636U :=
  prime_power_adjacent_window_both w636Q 0 w636P 463 w636Q w636U 2 5
    w636PrimeQ w636PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w636Complete : intervalExcluded 2 w636U :=
  intervalExcluded_join _ _ _ _ w635Complete w636Window (by decide +kernel)
theorem gap_at_least_three_w636 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w636U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w636Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w636PrimeQ
#print axioms w636Window
#print axioms gap_at_least_three_w636
end Erdos287
