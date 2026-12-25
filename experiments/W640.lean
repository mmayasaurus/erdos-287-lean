module
public import W639
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w640P : Nat := 154679873
def w640H : Nat := w640P^411
def w640N : Nat := 4*w640H
def w640Q : Nat := w640N-1
def w640U : Nat := 13590*(w640Q/5000)
private theorem w640BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w640BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w640BasePrime142169 : Nat.Prime 142169 := by norm_num
private theorem w640BasePrime154679873 : Nat.Prime 154679873 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(17,1),(142169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w640BasePrime2 | exact w640BasePrime17 | exact w640BasePrime142169
  · decide +kernel
theorem w640PrimeP : w640P.Prime := w640BasePrime154679873
theorem w640PrimeQ : w640Q.Prime :=
  companion_pair_pocklington w640P 411 w640Q w640N 3 11185 w640PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w640Window : intervalExcluded (w640Q+1) w640U :=
  prime_power_adjacent_window_both w640Q 0 w640P 410 w640Q w640U 2 10
    w640PrimeQ w640PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w640Complete : intervalExcluded 2 w640U :=
  intervalExcluded_join _ _ _ _ w639Complete w640Window (by decide +kernel)
theorem gap_at_least_three_w640 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w640U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w640Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w640PrimeQ
#print axioms w640Window
#print axioms gap_at_least_three_w640
end Erdos287
