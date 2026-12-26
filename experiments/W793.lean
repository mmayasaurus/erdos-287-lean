module
public import W792
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w793P : Nat := 22935630438827
def w793H : Nat := w793P^254
def w793N : Nat := 2*w793H
def w793Q : Nat := w793N-1
def w793U : Nat := 13590*(w793Q/5000)
private theorem w793BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w793BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w793BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w793BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w793BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w793BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w793BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w793BasePrime50909 : Nat.Prime 50909 := by norm_num
private theorem w793BasePrime10079983 : Nat.Prime 10079983 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,2),(11,1),(50909,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w793BasePrime2 | exact w793BasePrime3 | exact w793BasePrime11 | exact w793BasePrime50909
  · decide +kernel
private theorem w793BasePrime1638259317059 : Nat.Prime 1638259317059 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(13,1),(19,1),(47,1),(10079983,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w793BasePrime2 | exact w793BasePrime7 | exact w793BasePrime13 | exact w793BasePrime19 | exact w793BasePrime47 | exact w793BasePrime10079983
  · decide +kernel
private theorem w793BasePrime22935630438827 : Nat.Prime 22935630438827 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(1638259317059,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w793BasePrime2 | exact w793BasePrime7 | exact w793BasePrime1638259317059
  · decide +kernel
theorem w793PrimeP : w793P.Prime := w793BasePrime22935630438827
theorem w793PrimeQ : w793Q.Prime :=
  companion_pair_pocklington w793P 254 w793Q w793N 3 11276 w793PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w793Window : intervalExcluded (w793Q+1) w793U :=
  prime_power_adjacent_window_both w793Q 0 w793P 253 w793Q w793U 2 5
    w793PrimeQ w793PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w793Complete : intervalExcluded 2 w793U :=
  intervalExcluded_join _ _ _ _ w792Complete w793Window (by decide +kernel)
theorem gap_at_least_three_w793 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w793U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w793Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w793PrimeQ
#print axioms w793Window
#print axioms gap_at_least_three_w793
end Erdos287
