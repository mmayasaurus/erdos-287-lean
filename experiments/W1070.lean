module
public import W1069
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1070P : Nat := 1133566504123
def w1070H : Nat := w1070P^286
def w1070N : Nat := 8*w1070H
def w1070Q : Nat := w1070N-1
def w1070U : Nat := 13590*(w1070Q/5000)
private theorem w1070BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1070BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1070BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1070BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1070BasePrime1997 : Nat.Prime 1997 := by norm_num
private theorem w1070BasePrime129953 : Nat.Prime 129953 := by norm_num
private theorem w1070BasePrime7266451949 : Nat.Prime 7266451949 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(7,1),(1997,1),(129953,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1070BasePrime2 | exact w1070BasePrime7 | exact w1070BasePrime1997 | exact w1070BasePrime129953
  · decide +kernel
private theorem w1070BasePrime14532903899 : Nat.Prime 14532903899 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7266451949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1070BasePrime2 | exact w1070BasePrime7266451949
  · decide +kernel
private theorem w1070BasePrime1133566504123 : Nat.Prime 1133566504123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,1),(14532903899,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1070BasePrime2 | exact w1070BasePrime3 | exact w1070BasePrime13 | exact w1070BasePrime14532903899
  · decide +kernel
theorem w1070PrimeP : w1070P.Prime := w1070BasePrime1133566504123
theorem w1070PrimeQ : w1070Q.Prime :=
  companion_pair_pocklington w1070P 286 w1070Q w1070N 4 11457 w1070PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1070Window : intervalExcluded (w1070Q+1) w1070U :=
  prime_power_adjacent_window_both w1070Q 0 w1070P 285 w1070Q w1070U 2 21
    w1070PrimeQ w1070PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1070Complete : intervalExcluded 2 w1070U :=
  intervalExcluded_join _ _ _ _ w1069Complete w1070Window (by decide +kernel)
theorem gap_at_least_three_w1070 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1070U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1070Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1070PrimeQ
#print axioms w1070Window
#print axioms gap_at_least_three_w1070
end Erdos287
