module
public import W985
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w986P : Nat := 33611167
def w986H : Nat := w986P^456
def w986N : Nat := 2*w986H
def w986Q : Nat := w986N-1
def w986U : Nat := 13590*(w986Q/5000)
private theorem w986BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w986BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w986BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w986BasePrime6043 : Nat.Prime 6043 := by norm_num
private theorem w986BasePrime33611167 : Nat.Prime 33611167 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(103,1),(6043,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w986BasePrime2 | exact w986BasePrime3 | exact w986BasePrime103 | exact w986BasePrime6043
  · decide +kernel
theorem w986PrimeP : w986P.Prime := w986BasePrime33611167
theorem w986PrimeQ : w986Q.Prime :=
  companion_pair_pocklington w986P 456 w986Q w986N 9 11404 w986PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w986Window : intervalExcluded (w986Q+1) w986U :=
  prime_power_adjacent_window_both w986Q 0 w986P 455 w986Q w986U 2 5
    w986PrimeQ w986PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w986Complete : intervalExcluded 2 w986U :=
  intervalExcluded_join _ _ _ _ w985Complete w986Window (by decide +kernel)
theorem gap_at_least_three_w986 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w986U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w986Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w986PrimeQ
#print axioms w986Window
#print axioms gap_at_least_three_w986
end Erdos287
