module
public import W1087
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1088P : Nat := 387832097
def w1088H : Nat := w1088P^402
def w1088N : Nat := 2*w1088H
def w1088Q : Nat := w1088N-1
def w1088U : Nat := 13590*(w1088Q/5000)
private theorem w1088BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1088BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1088BasePrime136177 : Nat.Prime 136177 := by norm_num
private theorem w1088BasePrime387832097 : Nat.Prime 387832097 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(89,1),(136177,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1088BasePrime2 | exact w1088BasePrime89 | exact w1088BasePrime136177
  · decide +kernel
theorem w1088PrimeP : w1088P.Prime := w1088BasePrime387832097
theorem w1088PrimeQ : w1088Q.Prime :=
  companion_pair_pocklington w1088P 402 w1088Q w1088N 3 11472 w1088PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1088Window : intervalExcluded (w1088Q+1) w1088U :=
  prime_power_adjacent_window_both w1088Q 0 w1088P 401 w1088Q w1088U 2 5
    w1088PrimeQ w1088PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1088Complete : intervalExcluded 2 w1088U :=
  intervalExcluded_join _ _ _ _ w1087Complete w1088Window (by decide +kernel)
theorem gap_at_least_three_w1088 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1088U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1088Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1088PrimeQ
#print axioms w1088Window
#print axioms gap_at_least_three_w1088
end Erdos287
