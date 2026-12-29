module
public import W1252
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1253P : Nat := 2515241
def w1253H : Nat := w1253P^544
def w1253N : Nat := 2*w1253H
def w1253Q : Nat := w1253N-1
def w1253U : Nat := 13590*(w1253Q/5000)
private theorem w1253BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1253BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1253BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1253BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1253BasePrime691 : Nat.Prime 691 := by norm_num
private theorem w1253BasePrime2515241 : Nat.Prime 2515241 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(7,1),(13,1),(691,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1253BasePrime2 | exact w1253BasePrime5 | exact w1253BasePrime7 | exact w1253BasePrime13 | exact w1253BasePrime691
  · decide +kernel
theorem w1253PrimeP : w1253P.Prime := w1253BasePrime2515241
theorem w1253PrimeQ : w1253Q.Prime :=
  companion_pair_pocklington w1253P 544 w1253Q w1253N 9 11569 w1253PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1253Window : intervalExcluded (w1253Q+1) w1253U :=
  prime_power_adjacent_window_both w1253Q 0 w1253P 543 w1253Q w1253U 2 5
    w1253PrimeQ w1253PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1253Complete : intervalExcluded 2 w1253U :=
  intervalExcluded_join _ _ _ _ w1252Complete w1253Window (by decide +kernel)
theorem gap_at_least_three_w1253 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1253U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1253Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1253PrimeQ
#print axioms w1253Window
#print axioms gap_at_least_three_w1253
end Erdos287
