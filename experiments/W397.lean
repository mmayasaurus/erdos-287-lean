module
public import W396
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w397P : Nat := 616823717
def w397H : Nat := w397P^378
def w397N : Nat := 6*w397H
def w397Q : Nat := w397N-1
def w397U : Nat := 13590*(w397Q/5000)
private theorem w397BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w397BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w397BasePrime311 : Nat.Prime 311 := by norm_num
private theorem w397BasePrime29167 : Nat.Prime 29167 := by norm_num
private theorem w397BasePrime616823717 : Nat.Prime 616823717 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(17,1),(311,1),(29167,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w397BasePrime2 | exact w397BasePrime17 | exact w397BasePrime311 | exact w397BasePrime29167
  · decide +kernel
theorem w397PrimeP : w397P.Prime := w397BasePrime616823717
theorem w397PrimeQ : w397Q.Prime :=
  companion_pair_pocklington w397P 378 w397Q w397N 3 11042 w397PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w397Window : intervalExcluded (w397Q+1) w397U :=
  prime_power_adjacent_window_both w397Q 0 w397P 377 w397Q w397U 2 16
    w397PrimeQ w397PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w397Complete : intervalExcluded 2 w397U :=
  intervalExcluded_join _ _ _ _ w396Complete w397Window (by decide +kernel)
theorem gap_at_least_three_w397 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w397U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w397Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w397PrimeQ
#print axioms w397Window
#print axioms gap_at_least_three_w397
end Erdos287
