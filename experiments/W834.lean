module
public import W833
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w834P : Nat := 4027889
def w834H : Nat := w834P^515
def w834N : Nat := 6*w834H
def w834Q : Nat := w834N-1
def w834U : Nat := 13590*(w834Q/5000)
private theorem w834BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w834BasePrime227 : Nat.Prime 227 := by norm_num
private theorem w834BasePrime1109 : Nat.Prime 1109 := by norm_num
private theorem w834BasePrime4027889 : Nat.Prime 4027889 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(227,1),(1109,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w834BasePrime2 | exact w834BasePrime227 | exact w834BasePrime1109
  · decide +kernel
theorem w834PrimeP : w834P.Prime := w834BasePrime4027889
theorem w834PrimeQ : w834Q.Prime :=
  companion_pair_pocklington w834P 515 w834Q w834N 3 11304 w834PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w834Window : intervalExcluded (w834Q+1) w834U :=
  prime_power_adjacent_window_both w834Q 0 w834P 514 w834Q w834U 2 16
    w834PrimeQ w834PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w834Complete : intervalExcluded 2 w834U :=
  intervalExcluded_join _ _ _ _ w833Complete w834Window (by decide +kernel)
theorem gap_at_least_three_w834 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w834U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w834Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w834PrimeQ
#print axioms w834Window
#print axioms gap_at_least_three_w834
end Erdos287
