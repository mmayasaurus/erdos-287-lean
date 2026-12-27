module
public import W952
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w953P : Nat := 641409259
def w953H : Nat := w953P^389
def w953N : Nat := 2*w953H
def w953Q : Nat := w953N-1
def w953U : Nat := 13590*(w953Q/5000)
private theorem w953BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w953BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w953BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w953BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w953BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w953BasePrime4813 : Nat.Prime 4813 := by norm_num
private theorem w953BasePrime641409259 : Nat.Prime 641409259 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,1),(7,1),(19,1),(167,1),(4813,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w953BasePrime2 | exact w953BasePrime3 | exact w953BasePrime7 | exact w953BasePrime19 | exact w953BasePrime167 | exact w953BasePrime4813
  · decide +kernel
theorem w953PrimeP : w953P.Prime := w953BasePrime641409259
theorem w953PrimeQ : w953Q.Prime :=
  companion_pair_pocklington w953P 389 w953Q w953N 3 11383 w953PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w953Window : intervalExcluded (w953Q+1) w953U :=
  prime_power_adjacent_window_both w953Q 0 w953P 388 w953Q w953U 2 5
    w953PrimeQ w953PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w953Complete : intervalExcluded 2 w953U :=
  intervalExcluded_join _ _ _ _ w952Complete w953Window (by decide +kernel)
theorem gap_at_least_three_w953 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w953U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w953Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w953PrimeQ
#print axioms w953Window
#print axioms gap_at_least_three_w953
end Erdos287
