module
public import W1346
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1347P : Nat := 141660919
def w1347H : Nat := w1347P^429
def w1347N : Nat := 6*w1347H
def w1347Q : Nat := w1347N-1
def w1347U : Nat := 13590*(w1347Q/5000)
private theorem w1347BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1347BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1347BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1347BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1347BasePrime7207 : Nat.Prime 7207 := by norm_num
private theorem w1347BasePrime1124293 : Nat.Prime 1124293 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(13,1),(7207,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1347BasePrime2 | exact w1347BasePrime3 | exact w1347BasePrime13 | exact w1347BasePrime7207
  · decide +kernel
private theorem w1347BasePrime141660919 : Nat.Prime 141660919 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,2),(7,1),(1124293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1347BasePrime2 | exact w1347BasePrime3 | exact w1347BasePrime7 | exact w1347BasePrime1124293
  · decide +kernel
theorem w1347PrimeP : w1347P.Prime := w1347BasePrime141660919
theorem w1347PrimeQ : w1347Q.Prime :=
  companion_pair_pocklington w1347P 429 w1347Q w1347N 3 11620 w1347PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1347Window : intervalExcluded (w1347Q+1) w1347U :=
  prime_power_adjacent_window_both w1347Q 0 w1347P 428 w1347Q w1347U 2 16
    w1347PrimeQ w1347PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1347Complete : intervalExcluded 2 w1347U :=
  intervalExcluded_join _ _ _ _ w1346Complete w1347Window (by decide +kernel)
theorem gap_at_least_three_w1347 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1347U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1347Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1347PrimeQ
#print axioms w1347Window
#print axioms gap_at_least_three_w1347
end Erdos287
