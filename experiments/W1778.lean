module
public import W1777
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1778P : Nat := 70118286817
def w1778H : Nat := w1778P^330
def w1778N : Nat := 6*w1778H
def w1778Q : Nat := w1778N-1
def w1778U : Nat := 13590*(w1778Q/5000)
private theorem w1778BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1778BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1778BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1778BasePrime1019 : Nat.Prime 1019 := by norm_num
private theorem w1778BasePrime35839 : Nat.Prime 35839 := by norm_num
private theorem w1778BasePrime730398821 : Nat.Prime 730398821 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(1019,1),(35839,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1778BasePrime2 | exact w1778BasePrime5 | exact w1778BasePrime1019 | exact w1778BasePrime35839
  · decide +kernel
private theorem w1778BasePrime70118286817 : Nat.Prime 70118286817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(730398821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1778BasePrime2 | exact w1778BasePrime3 | exact w1778BasePrime730398821
  · decide +kernel
theorem w1778PrimeP : w1778P.Prime := w1778BasePrime70118286817
theorem w1778PrimeQ : w1778Q.Prime :=
  companion_pair_pocklington w1778P 330 w1778Q w1778N 3 11894 w1778PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1778Window : intervalExcluded (w1778Q+1) w1778U :=
  prime_power_adjacent_window_both w1778Q 0 w1778P 329 w1778Q w1778U 2 16
    w1778PrimeQ w1778PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1778Complete : intervalExcluded 2 w1778U :=
  intervalExcluded_join _ _ _ _ w1777Complete w1778Window (by decide +kernel)
theorem gap_at_least_three_w1778 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1778U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1778Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1778PrimeQ
#print axioms w1778Window
#print axioms gap_at_least_three_w1778
end Erdos287
