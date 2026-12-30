module
public import W1375
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1376P : Nat := 518448673
def w1376H : Nat := w1376P^402
def w1376N : Nat := 6*w1376H
def w1376Q : Nat := w1376N-1
def w1376U : Nat := 13590*(w1376Q/5000)
private theorem w1376BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1376BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1376BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1376BasePrime229 : Nat.Prime 229 := by norm_num
private theorem w1376BasePrime1123 : Nat.Prime 1123 := by norm_num
private theorem w1376BasePrime518448673 : Nat.Prime 518448673 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,2),(7,1),(229,1),(1123,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1376BasePrime2 | exact w1376BasePrime3 | exact w1376BasePrime7 | exact w1376BasePrime229 | exact w1376BasePrime1123
  · decide +kernel
theorem w1376PrimeP : w1376P.Prime := w1376BasePrime518448673
theorem w1376PrimeQ : w1376Q.Prime :=
  companion_pair_pocklington w1376P 402 w1376Q w1376N 3 11642 w1376PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1376Window : intervalExcluded (w1376Q+1) w1376U :=
  prime_power_adjacent_window_both w1376Q 0 w1376P 401 w1376Q w1376U 2 16
    w1376PrimeQ w1376PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1376Complete : intervalExcluded 2 w1376U :=
  intervalExcluded_join _ _ _ _ w1375Complete w1376Window (by decide +kernel)
theorem gap_at_least_three_w1376 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1376U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1376Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1376PrimeQ
#print axioms w1376Window
#print axioms gap_at_least_three_w1376
end Erdos287
