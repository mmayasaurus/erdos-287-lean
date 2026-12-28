module
public import W1168
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1169P : Nat := 109969450937
def w1169H : Nat := w1169P^314
def w1169N : Nat := 6*w1169H
def w1169Q : Nat := w1169N-1
def w1169U : Nat := 13590*(w1169Q/5000)
private theorem w1169BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1169BasePrime823 : Nat.Prime 823 := by norm_num
private theorem w1169BasePrime499 : Nat.Prime 499 := by norm_num
private theorem w1169BasePrime523 : Nat.Prime 523 := by norm_num
private theorem w1169BasePrime16702529 : Nat.Prime 16702529 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(499,1),(523,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1169BasePrime2 | exact w1169BasePrime499 | exact w1169BasePrime523
  · decide +kernel
private theorem w1169BasePrime109969450937 : Nat.Prime 109969450937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(823,1),(16702529,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1169BasePrime2 | exact w1169BasePrime823 | exact w1169BasePrime16702529
  · decide +kernel
theorem w1169PrimeP : w1169P.Prime := w1169BasePrime109969450937
theorem w1169PrimeQ : w1169Q.Prime :=
  companion_pair_pocklington w1169P 314 w1169Q w1169N 3 11521 w1169PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1169Window : intervalExcluded (w1169Q+1) w1169U :=
  prime_power_adjacent_window_both w1169Q 0 w1169P 313 w1169Q w1169U 2 16
    w1169PrimeQ w1169PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1169Complete : intervalExcluded 2 w1169U :=
  intervalExcluded_join _ _ _ _ w1168Complete w1169Window (by decide +kernel)
theorem gap_at_least_three_w1169 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1169U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1169Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1169PrimeQ
#print axioms w1169Window
#print axioms gap_at_least_three_w1169
end Erdos287
