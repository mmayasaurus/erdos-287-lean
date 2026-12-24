module
public import W339
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w340P : Nat := 295473397
def w340H : Nat := w340P^391
def w340N : Nat := 6*w340H
def w340Q : Nat := w340N-1
def w340U : Nat := 13590*(w340Q/5000)
private theorem w340BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w340BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w340BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w340BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w340BasePrime30817 : Nat.Prime 30817 := by norm_num
private theorem w340BasePrime295473397 : Nat.Prime 295473397 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(17,1),(47,1),(30817,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w340BasePrime2 | exact w340BasePrime3 | exact w340BasePrime17 | exact w340BasePrime47 | exact w340BasePrime30817
  · decide +kernel
theorem w340PrimeP : w340P.Prime := w340BasePrime295473397
theorem w340PrimeQ : w340Q.Prime :=
  companion_pair_pocklington w340P 391 w340Q w340N 3 11006 w340PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w340Window : intervalExcluded (w340Q+1) w340U :=
  prime_power_adjacent_window_both w340Q 0 w340P 390 w340Q w340U 2 16
    w340PrimeQ w340PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w340Complete : intervalExcluded 2 w340U :=
  intervalExcluded_join _ _ _ _ w339Complete w340Window (by decide +kernel)
theorem gap_at_least_three_w340 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w340U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w340Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w340PrimeQ
#print axioms w340Window
#print axioms gap_at_least_three_w340
end Erdos287
