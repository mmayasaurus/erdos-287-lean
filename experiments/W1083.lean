module
public import W1082
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1083P : Nat := 125112619067
def w1083H : Nat := w1083P^311
def w1083N : Nat := 4*w1083H
def w1083Q : Nat := w1083N-1
def w1083U : Nat := 13590*(w1083Q/5000)
private theorem w1083BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1083BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1083BasePrime443 : Nat.Prime 443 := by norm_num
private theorem w1083BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1083BasePrime14281 : Nat.Prime 14281 := by norm_num
private theorem w1083BasePrime1370977 : Nat.Prime 1370977 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,5),(3,1),(14281,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1083BasePrime2 | exact w1083BasePrime3 | exact w1083BasePrime14281
  · decide +kernel
private theorem w1083BasePrime125112619067 : Nat.Prime 125112619067 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(103,1),(443,1),(1370977,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1083BasePrime2 | exact w1083BasePrime103 | exact w1083BasePrime443 | exact w1083BasePrime1370977
  · decide +kernel
theorem w1083PrimeP : w1083P.Prime := w1083BasePrime125112619067
theorem w1083PrimeQ : w1083Q.Prime :=
  companion_pair_pocklington w1083P 311 w1083Q w1083N 4 11468 w1083PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1083Window : intervalExcluded (w1083Q+1) w1083U :=
  prime_power_adjacent_window_both w1083Q 0 w1083P 310 w1083Q w1083U 2 10
    w1083PrimeQ w1083PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1083Complete : intervalExcluded 2 w1083U :=
  intervalExcluded_join _ _ _ _ w1082Complete w1083Window (by decide +kernel)
theorem gap_at_least_three_w1083 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1083U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1083Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1083PrimeQ
#print axioms w1083Window
#print axioms gap_at_least_three_w1083
end Erdos287
