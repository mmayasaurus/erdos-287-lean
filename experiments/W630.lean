module
public import W629
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w630P : Nat := 152609857
def w630H : Nat := w630P^411
def w630N : Nat := 6*w630H
def w630Q : Nat := w630N-1
def w630U : Nat := 13590*(w630Q/5000)
private theorem w630BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w630BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w630BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w630BasePrime271 : Nat.Prime 271 := by norm_num
private theorem w630BasePrime419 : Nat.Prime 419 := by norm_num
private theorem w630BasePrime152609857 : Nat.Prime 152609857 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,6),(3,1),(7,1),(271,1),(419,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w630BasePrime2 | exact w630BasePrime3 | exact w630BasePrime7 | exact w630BasePrime271 | exact w630BasePrime419
  · decide +kernel
theorem w630PrimeP : w630P.Prime := w630BasePrime152609857
theorem w630PrimeQ : w630Q.Prime :=
  companion_pair_pocklington w630P 411 w630Q w630N 3 11177 w630PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w630Window : intervalExcluded (w630Q+1) w630U :=
  prime_power_adjacent_window_both w630Q 0 w630P 410 w630Q w630U 2 16
    w630PrimeQ w630PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w630Complete : intervalExcluded 2 w630U :=
  intervalExcluded_join _ _ _ _ w629Complete w630Window (by decide +kernel)
theorem gap_at_least_three_w630 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w630U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w630Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w630PrimeQ
#print axioms w630Window
#print axioms gap_at_least_three_w630
end Erdos287
