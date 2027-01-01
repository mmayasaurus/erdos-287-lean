module
public import W1618
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1619P : Nat := 31219405103
def w1619H : Nat := w1619P^338
def w1619N : Nat := 8*w1619H
def w1619Q : Nat := w1619N-1
def w1619U : Nat := 13590*(w1619Q/5000)
private theorem w1619BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1619BasePrime439 : Nat.Prime 439 := by norm_num
private theorem w1619BasePrime8681 : Nat.Prime 8681 := by norm_num
private theorem w1619BasePrime1111169 : Nat.Prime 1111169 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,7),(8681,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1619BasePrime2 | exact w1619BasePrime8681
  · decide +kernel
private theorem w1619BasePrime35557409 : Nat.Prime 35557409 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(1111169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1619BasePrime2 | exact w1619BasePrime1111169
  · decide +kernel
private theorem w1619BasePrime31219405103 : Nat.Prime 31219405103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(439,1),(35557409,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1619BasePrime2 | exact w1619BasePrime439 | exact w1619BasePrime35557409
  · decide +kernel
theorem w1619PrimeP : w1619P.Prime := w1619BasePrime31219405103
theorem w1619PrimeQ : w1619Q.Prime :=
  companion_pair_pocklington w1619P 338 w1619Q w1619N 4 11788 w1619PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1619Window : intervalExcluded (w1619Q+1) w1619U :=
  prime_power_adjacent_window_both w1619Q 0 w1619P 337 w1619Q w1619U 2 21
    w1619PrimeQ w1619PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1619Complete : intervalExcluded 2 w1619U :=
  intervalExcluded_join _ _ _ _ w1618Complete w1619Window (by decide +kernel)
theorem gap_at_least_three_w1619 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1619U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1619Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1619PrimeQ
#print axioms w1619Window
#print axioms gap_at_least_three_w1619
end Erdos287
