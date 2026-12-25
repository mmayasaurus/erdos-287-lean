module
public import W429
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w430P : Nat := 12231917681
def w430H : Nat := w430P^330
def w430N : Nat := 2*w430H
def w430Q : Nat := w430N-1
def w430U : Nat := 13590*(w430Q/5000)
private theorem w430BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w430BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w430BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w430BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w430BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w430BasePrime643 : Nat.Prime 643 := by norm_num
private theorem w430BasePrime152898971 : Nat.Prime 152898971 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,1),(43,1),(79,1),(643,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w430BasePrime2 | exact w430BasePrime5 | exact w430BasePrime7 | exact w430BasePrime43 | exact w430BasePrime79 | exact w430BasePrime643
  · decide +kernel
private theorem w430BasePrime12231917681 : Nat.Prime 12231917681 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(152898971,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w430BasePrime2 | exact w430BasePrime5 | exact w430BasePrime152898971
  · decide +kernel
theorem w430PrimeP : w430P.Prime := w430BasePrime12231917681
theorem w430PrimeQ : w430Q.Prime :=
  companion_pair_pocklington w430P 330 w430Q w430N 17 11061 w430PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w430Window : intervalExcluded (w430Q+1) w430U :=
  prime_power_adjacent_window_both w430Q 0 w430P 329 w430Q w430U 2 5
    w430PrimeQ w430PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w430Complete : intervalExcluded 2 w430U :=
  intervalExcluded_join _ _ _ _ w429Complete w430Window (by decide +kernel)
theorem gap_at_least_three_w430 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w430U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w430Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w430PrimeQ
#print axioms w430Window
#print axioms gap_at_least_three_w430
end Erdos287
