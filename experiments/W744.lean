module
public import W743
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w744P : Nat := 1857509
def w744H : Nat := w744P^540
def w744N : Nat := 2*w744H
def w744Q : Nat := w744N-1
def w744U : Nat := 13590*(w744Q/5000)
private theorem w744BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w744BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w744BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w744BasePrime239 : Nat.Prime 239 := by norm_num
private theorem w744BasePrime1857509 : Nat.Prime 1857509 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(29,1),(67,1),(239,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w744BasePrime2 | exact w744BasePrime29 | exact w744BasePrime67 | exact w744BasePrime239
  · decide +kernel
theorem w744PrimeP : w744P.Prime := w744BasePrime1857509
theorem w744PrimeQ : w744Q.Prime :=
  companion_pair_pocklington w744P 540 w744Q w744N 21 11248 w744PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w744Window : intervalExcluded (w744Q+1) w744U :=
  prime_power_adjacent_window_both w744Q 0 w744P 539 w744Q w744U 2 5
    w744PrimeQ w744PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w744Complete : intervalExcluded 2 w744U :=
  intervalExcluded_join _ _ _ _ w743Complete w744Window (by decide +kernel)
theorem gap_at_least_three_w744 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w744U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w744Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w744PrimeQ
#print axioms w744Window
#print axioms gap_at_least_three_w744
end Erdos287
