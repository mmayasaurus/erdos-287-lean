module
public import W1178
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1179P : Nat := 2520545267
def w1179H : Nat := w1179P^369
def w1179N : Nat := 4*w1179H
def w1179Q : Nat := w1179N-1
def w1179U : Nat := 13590*(w1179Q/5000)
private theorem w1179BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1179BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1179BasePrime1987 : Nat.Prime 1987 := by norm_num
private theorem w1179BasePrime21871 : Nat.Prime 21871 := by norm_num
private theorem w1179BasePrime2520545267 : Nat.Prime 2520545267 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(29,1),(1987,1),(21871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1179BasePrime2 | exact w1179BasePrime29 | exact w1179BasePrime1987 | exact w1179BasePrime21871
  · decide +kernel
theorem w1179PrimeP : w1179P.Prime := w1179BasePrime2520545267
theorem w1179PrimeQ : w1179Q.Prime :=
  companion_pair_pocklington w1179P 369 w1179Q w1179N 3 11528 w1179PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1179Window : intervalExcluded (w1179Q+1) w1179U :=
  prime_power_adjacent_window_both w1179Q 0 w1179P 368 w1179Q w1179U 2 10
    w1179PrimeQ w1179PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1179Complete : intervalExcluded 2 w1179U :=
  intervalExcluded_join _ _ _ _ w1178Complete w1179Window (by decide +kernel)
theorem gap_at_least_three_w1179 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1179U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1179Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1179PrimeQ
#print axioms w1179Window
#print axioms gap_at_least_three_w1179
end Erdos287
