module
public import W1201
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1202P : Nat := 3096093523
def w1202H : Nat := w1202P^366
def w1202N : Nat := 2*w1202H
def w1202Q : Nat := w1202N-1
def w1202U : Nat := 13590*(w1202Q/5000)
private theorem w1202BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1202BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1202BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1202BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1202BasePrime370169 : Nat.Prime 370169 := by norm_num
private theorem w1202BasePrime516015587 : Nat.Prime 516015587 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(41,1),(370169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1202BasePrime2 | exact w1202BasePrime17 | exact w1202BasePrime41 | exact w1202BasePrime370169
  · decide +kernel
private theorem w1202BasePrime3096093523 : Nat.Prime 3096093523 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(516015587,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1202BasePrime2 | exact w1202BasePrime3 | exact w1202BasePrime516015587
  · decide +kernel
theorem w1202PrimeP : w1202P.Prime := w1202BasePrime3096093523
theorem w1202PrimeQ : w1202Q.Prime :=
  companion_pair_pocklington w1202P 366 w1202Q w1202N 3 11542 w1202PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1202Window : intervalExcluded (w1202Q+1) w1202U :=
  prime_power_adjacent_window_both w1202Q 0 w1202P 365 w1202Q w1202U 2 5
    w1202PrimeQ w1202PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1202Complete : intervalExcluded 2 w1202U :=
  intervalExcluded_join _ _ _ _ w1201Complete w1202Window (by decide +kernel)
theorem gap_at_least_three_w1202 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1202U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1202Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1202PrimeQ
#print axioms w1202Window
#print axioms gap_at_least_three_w1202
end Erdos287
