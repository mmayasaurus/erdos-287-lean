module
public import W711
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w712P : Nat := 32423707
def w712H : Nat := w712P^450
def w712N : Nat := 2*w712H
def w712Q : Nat := w712N-1
def w712U : Nat := 13590*(w712Q/5000)
private theorem w712BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w712BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w712BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w712BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w712BasePrime2767 : Nat.Prime 2767 := by norm_num
private theorem w712BasePrime32423707 : Nat.Prime 32423707 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(7,1),(31,1),(2767,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w712BasePrime2 | exact w712BasePrime3 | exact w712BasePrime7 | exact w712BasePrime31 | exact w712BasePrime2767
  · decide +kernel
theorem w712PrimeP : w712P.Prime := w712BasePrime32423707
theorem w712PrimeQ : w712Q.Prime :=
  companion_pair_pocklington w712P 450 w712Q w712N 3 11230 w712PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w712Window : intervalExcluded (w712Q+1) w712U :=
  prime_power_adjacent_window_both w712Q 0 w712P 449 w712Q w712U 2 5
    w712PrimeQ w712PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w712Complete : intervalExcluded 2 w712U :=
  intervalExcluded_join _ _ _ _ w711Complete w712Window (by decide +kernel)
theorem gap_at_least_three_w712 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w712U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w712Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w712PrimeQ
#print axioms w712Window
#print axioms gap_at_least_three_w712
end Erdos287
