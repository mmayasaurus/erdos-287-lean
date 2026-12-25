module
public import W345
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w346P : Nat := 5440361
def w346H : Nat := w346P^492
def w346N : Nat := 2*w346H
def w346Q : Nat := w346N-1
def w346U : Nat := 13590*(w346Q/5000)
private theorem w346BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w346BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w346BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w346BasePrime3163 : Nat.Prime 3163 := by norm_num
private theorem w346BasePrime5440361 : Nat.Prime 5440361 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(5,1),(43,1),(3163,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w346BasePrime2 | exact w346BasePrime5 | exact w346BasePrime43 | exact w346BasePrime3163
  · decide +kernel
theorem w346PrimeP : w346P.Prime := w346BasePrime5440361
theorem w346PrimeQ : w346Q.Prime :=
  companion_pair_pocklington w346P 492 w346Q w346N 9 11011 w346PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w346Window : intervalExcluded (w346Q+1) w346U :=
  prime_power_adjacent_window_both w346Q 0 w346P 491 w346Q w346U 2 5
    w346PrimeQ w346PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w346Complete : intervalExcluded 2 w346U :=
  intervalExcluded_join _ _ _ _ w345Complete w346Window (by decide +kernel)
theorem gap_at_least_three_w346 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w346U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w346Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w346PrimeQ
#print axioms w346Window
#print axioms gap_at_least_three_w346
end Erdos287
