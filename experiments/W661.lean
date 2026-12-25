module
public import W660
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w661P : Nat := 58671577
def w661H : Nat := w661P^434
def w661N : Nat := 2*w661H
def w661Q : Nat := w661N-1
def w661U : Nat := 13590*(w661Q/5000)
private theorem w661BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w661BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w661BasePrime814883 : Nat.Prime 814883 := by norm_num
private theorem w661BasePrime58671577 : Nat.Prime 58671577 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(814883,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w661BasePrime2 | exact w661BasePrime3 | exact w661BasePrime814883
  · decide +kernel
theorem w661PrimeP : w661P.Prime := w661BasePrime58671577
theorem w661PrimeQ : w661Q.Prime :=
  companion_pair_pocklington w661P 434 w661Q w661N 3 11202 w661PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w661Window : intervalExcluded (w661Q+1) w661U :=
  prime_power_adjacent_window_both w661Q 0 w661P 433 w661Q w661U 2 5
    w661PrimeQ w661PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w661Complete : intervalExcluded 2 w661U :=
  intervalExcluded_join _ _ _ _ w660Complete w661Window (by decide +kernel)
theorem gap_at_least_three_w661 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w661U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w661Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w661PrimeQ
#print axioms w661Window
#print axioms gap_at_least_three_w661
end Erdos287
