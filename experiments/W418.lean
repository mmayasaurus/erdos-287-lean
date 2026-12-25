module
public import W417
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w418P : Nat := 73306069
def w418H : Nat := w418P^423
def w418N : Nat := 6*w418H
def w418Q : Nat := w418N-1
def w418U : Nat := 13590*(w418Q/5000)
private theorem w418BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w418BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w418BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w418BasePrime555349 : Nat.Prime 555349 := by norm_num
private theorem w418BasePrime73306069 : Nat.Prime 73306069 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(555349,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w418BasePrime2 | exact w418BasePrime3 | exact w418BasePrime11 | exact w418BasePrime555349
  · decide +kernel
theorem w418PrimeP : w418P.Prime := w418BasePrime73306069
theorem w418PrimeQ : w418Q.Prime :=
  companion_pair_pocklington w418P 423 w418Q w418N 3 11056 w418PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w418Window : intervalExcluded (w418Q+1) w418U :=
  prime_power_adjacent_window_both w418Q 0 w418P 422 w418Q w418U 2 16
    w418PrimeQ w418PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w418Complete : intervalExcluded 2 w418U :=
  intervalExcluded_join _ _ _ _ w417Complete w418Window (by decide +kernel)
theorem gap_at_least_three_w418 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w418U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w418Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w418PrimeQ
#print axioms w418Window
#print axioms gap_at_least_three_w418
end Erdos287
