module
public import W440
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w441P : Nat := 7599797
def w441H : Nat := w441P^484
def w441N : Nat := 2*w441H
def w441Q : Nat := w441N-1
def w441U : Nat := 13590*(w441Q/5000)
private theorem w441BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w441BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w441BasePrime158329 : Nat.Prime 158329 := by norm_num
private theorem w441BasePrime1899949 : Nat.Prime 1899949 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,1),(158329,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w441BasePrime2 | exact w441BasePrime3 | exact w441BasePrime158329
  · decide +kernel
private theorem w441BasePrime7599797 : Nat.Prime 7599797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(1899949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w441BasePrime2 | exact w441BasePrime1899949
  · decide +kernel
theorem w441PrimeP : w441P.Prime := w441BasePrime7599797
theorem w441PrimeQ : w441Q.Prime :=
  companion_pair_pocklington w441P 484 w441Q w441N 5 11066 w441PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w441Window : intervalExcluded (w441Q+1) w441U :=
  prime_power_adjacent_window_both w441Q 0 w441P 483 w441Q w441U 2 5
    w441PrimeQ w441PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w441Complete : intervalExcluded 2 w441U :=
  intervalExcluded_join _ _ _ _ w440Complete w441Window (by decide +kernel)
theorem gap_at_least_three_w441 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w441U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w441Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w441PrimeQ
#print axioms w441Window
#print axioms gap_at_least_three_w441
end Erdos287
