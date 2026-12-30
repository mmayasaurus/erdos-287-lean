module
public import W1339
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1340P : Nat := 36477293257
def w1340H : Nat := w1340P^331
def w1340N : Nat := 8*w1340H
def w1340Q : Nat := w1340N-1
def w1340U : Nat := 13590*(w1340Q/5000)
private theorem w1340BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1340BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1340BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1340BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1340BasePrime146849 : Nat.Prime 146849 := by norm_num
private theorem w1340BasePrime22027351 : Nat.Prime 22027351 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,1),(3,1),(5,2),(146849,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1340BasePrime2 | exact w1340BasePrime3 | exact w1340BasePrime5 | exact w1340BasePrime146849
  · decide +kernel
private theorem w1340BasePrime36477293257 : Nat.Prime 36477293257 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(23,1),(22027351,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1340BasePrime2 | exact w1340BasePrime3 | exact w1340BasePrime23 | exact w1340BasePrime22027351
  · decide +kernel
theorem w1340PrimeP : w1340P.Prime := w1340BasePrime36477293257
theorem w1340PrimeQ : w1340Q.Prime :=
  companion_pair_pocklington w1340P 331 w1340Q w1340N 3 11618 w1340PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1340Window : intervalExcluded (w1340Q+1) w1340U :=
  prime_power_adjacent_window_both w1340Q 0 w1340P 330 w1340Q w1340U 2 21
    w1340PrimeQ w1340PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1340Complete : intervalExcluded 2 w1340U :=
  intervalExcluded_join _ _ _ _ w1339Complete w1340Window (by decide +kernel)
theorem gap_at_least_three_w1340 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1340U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1340Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1340PrimeQ
#print axioms w1340Window
#print axioms gap_at_least_three_w1340
end Erdos287
