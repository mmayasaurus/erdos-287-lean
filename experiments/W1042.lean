module
public import W1041
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1042P : Nat := 741507614873
def w1042H : Nat := w1042P^290
def w1042N : Nat := 8*w1042H
def w1042Q : Nat := w1042N-1
def w1042U : Nat := 13590*(w1042Q/5000)
private theorem w1042BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1042BasePrime4871 : Nat.Prime 4871 := by norm_num
private theorem w1042BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1042BasePrime176191 : Nat.Prime 176191 := by norm_num
private theorem w1042BasePrime19028629 : Nat.Prime 19028629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(176191,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1042BasePrime2 | exact w1042BasePrime3 | exact w1042BasePrime176191
  · decide +kernel
private theorem w1042BasePrime741507614873 : Nat.Prime 741507614873 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(4871,1),(19028629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1042BasePrime2 | exact w1042BasePrime4871 | exact w1042BasePrime19028629
  · decide +kernel
theorem w1042PrimeP : w1042P.Prime := w1042BasePrime741507614873
theorem w1042PrimeQ : w1042Q.Prime :=
  companion_pair_pocklington w1042P 290 w1042Q w1042N 4 11440 w1042PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1042Window : intervalExcluded (w1042Q+1) w1042U :=
  prime_power_adjacent_window_both w1042Q 0 w1042P 289 w1042Q w1042U 2 21
    w1042PrimeQ w1042PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1042Complete : intervalExcluded 2 w1042U :=
  intervalExcluded_join _ _ _ _ w1041Complete w1042Window (by decide +kernel)
theorem gap_at_least_three_w1042 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1042U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1042Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1042PrimeQ
#print axioms w1042Window
#print axioms gap_at_least_three_w1042
end Erdos287
