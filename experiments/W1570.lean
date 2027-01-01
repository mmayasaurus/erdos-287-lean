module
public import W1569
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1570P : Nat := 12746381
def w1570H : Nat := w1570P^498
def w1570N : Nat := 2*w1570H
def w1570Q : Nat := w1570N-1
def w1570U : Nat := 13590*(w1570Q/5000)
private theorem w1570BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1570BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1570BasePrime637319 : Nat.Prime 637319 := by norm_num
private theorem w1570BasePrime12746381 : Nat.Prime 12746381 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(637319,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1570BasePrime2 | exact w1570BasePrime5 | exact w1570BasePrime637319
  · decide +kernel
theorem w1570PrimeP : w1570P.Prime := w1570BasePrime12746381
theorem w1570PrimeQ : w1570Q.Prime :=
  companion_pair_pocklington w1570P 498 w1570Q w1570N 15 11757 w1570PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1570Window : intervalExcluded (w1570Q+1) w1570U :=
  prime_power_adjacent_window_both w1570Q 0 w1570P 497 w1570Q w1570U 2 5
    w1570PrimeQ w1570PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1570Complete : intervalExcluded 2 w1570U :=
  intervalExcluded_join _ _ _ _ w1569Complete w1570Window (by decide +kernel)
theorem gap_at_least_three_w1570 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1570U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1570Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1570PrimeQ
#print axioms w1570Window
#print axioms gap_at_least_three_w1570
end Erdos287
