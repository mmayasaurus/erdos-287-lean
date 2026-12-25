module
public import W489
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w490P : Nat := 60640519
def w490H : Nat := w490P^429
def w490N : Nat := 2*w490H
def w490Q : Nat := w490N-1
def w490U : Nat := 13590*(w490Q/5000)
private theorem w490BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w490BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w490BasePrime1979 : Nat.Prime 1979 := by norm_num
private theorem w490BasePrime5107 : Nat.Prime 5107 := by norm_num
private theorem w490BasePrime60640519 : Nat.Prime 60640519 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(1979,1),(5107,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w490BasePrime2 | exact w490BasePrime3 | exact w490BasePrime1979 | exact w490BasePrime5107
  · decide +kernel
theorem w490PrimeP : w490P.Prime := w490BasePrime60640519
theorem w490PrimeQ : w490Q.Prime :=
  companion_pair_pocklington w490P 429 w490Q w490N 3 11094 w490PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w490Window : intervalExcluded (w490Q+1) w490U :=
  prime_power_adjacent_window_both w490Q 0 w490P 428 w490Q w490U 2 5
    w490PrimeQ w490PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w490Complete : intervalExcluded 2 w490U :=
  intervalExcluded_join _ _ _ _ w489Complete w490Window (by decide +kernel)
theorem gap_at_least_three_w490 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w490U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w490Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w490PrimeQ
#print axioms w490Window
#print axioms gap_at_least_three_w490
end Erdos287
