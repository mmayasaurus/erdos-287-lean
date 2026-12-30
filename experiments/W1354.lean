module
public import W1353
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1354P : Nat := 936599663
def w1354H : Nat := w1354P^390
def w1354N : Nat := 2*w1354H
def w1354Q : Nat := w1354N-1
def w1354U : Nat := 13590*(w1354Q/5000)
private theorem w1354BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1354BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1354BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1354BasePrime401 : Nat.Prime 401 := by norm_num
private theorem w1354BasePrime4027 : Nat.Prime 4027 := by norm_num
private theorem w1354BasePrime468299831 : Nat.Prime 468299831 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=31) (factorization:=[(2,1),(5,1),(29,1),(401,1),(4027,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1354BasePrime2 | exact w1354BasePrime5 | exact w1354BasePrime29 | exact w1354BasePrime401 | exact w1354BasePrime4027
  · decide +kernel
private theorem w1354BasePrime936599663 : Nat.Prime 936599663 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(468299831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1354BasePrime2 | exact w1354BasePrime468299831
  · decide +kernel
theorem w1354PrimeP : w1354P.Prime := w1354BasePrime936599663
theorem w1354PrimeQ : w1354Q.Prime :=
  companion_pair_pocklington w1354P 390 w1354Q w1354N 3 11626 w1354PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1354Window : intervalExcluded (w1354Q+1) w1354U :=
  prime_power_adjacent_window_both w1354Q 0 w1354P 389 w1354Q w1354U 2 5
    w1354PrimeQ w1354PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1354Complete : intervalExcluded 2 w1354U :=
  intervalExcluded_join _ _ _ _ w1353Complete w1354Window (by decide +kernel)
theorem gap_at_least_three_w1354 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1354U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1354Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1354PrimeQ
#print axioms w1354Window
#print axioms gap_at_least_three_w1354
end Erdos287
