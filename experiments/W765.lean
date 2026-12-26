module
public import W764
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w765P : Nat := 13158823
def w765H : Nat := w765P^476
def w765N : Nat := 2*w765H
def w765Q : Nat := w765N-1
def w765U : Nat := 13590*(w765Q/5000)
private theorem w765BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w765BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w765BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w765BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w765BasePrime733 : Nat.Prime 733 := by norm_num
private theorem w765BasePrime2193137 : Nat.Prime 2193137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(11,1),(17,1),(733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w765BasePrime2 | exact w765BasePrime11 | exact w765BasePrime17 | exact w765BasePrime733
  · decide +kernel
private theorem w765BasePrime13158823 : Nat.Prime 13158823 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(2193137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w765BasePrime2 | exact w765BasePrime3 | exact w765BasePrime2193137
  · decide +kernel
theorem w765PrimeP : w765P.Prime := w765BasePrime13158823
theorem w765PrimeQ : w765Q.Prime :=
  companion_pair_pocklington w765P 476 w765Q w765N 9 11260 w765PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w765Window : intervalExcluded (w765Q+1) w765U :=
  prime_power_adjacent_window_both w765Q 0 w765P 475 w765Q w765U 2 5
    w765PrimeQ w765PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w765Complete : intervalExcluded 2 w765U :=
  intervalExcluded_join _ _ _ _ w764Complete w765Window (by decide +kernel)
theorem gap_at_least_three_w765 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w765U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w765Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w765PrimeQ
#print axioms w765Window
#print axioms gap_at_least_three_w765
end Erdos287
