module
public import W1383
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1384P : Nat := 4550360461
def w1384H : Nat := w1384P^363
def w1384N : Nat := 2*w1384H
def w1384Q : Nat := w1384N-1
def w1384U : Nat := 13590*(w1384Q/5000)
private theorem w1384BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1384BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1384BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1384BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1384BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1384BasePrime19441 : Nat.Prime 19441 := by norm_num
private theorem w1384BasePrime4550360461 : Nat.Prime 4550360461 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(47,1),(83,1),(19441,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1384BasePrime2 | exact w1384BasePrime3 | exact w1384BasePrime5 | exact w1384BasePrime47 | exact w1384BasePrime83 | exact w1384BasePrime19441
  · decide +kernel
theorem w1384PrimeP : w1384P.Prime := w1384BasePrime4550360461
theorem w1384PrimeQ : w1384Q.Prime :=
  companion_pair_pocklington w1384P 363 w1384Q w1384N 15 11649 w1384PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1384Window : intervalExcluded (w1384Q+1) w1384U :=
  prime_power_adjacent_window_both w1384Q 0 w1384P 362 w1384Q w1384U 2 5
    w1384PrimeQ w1384PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1384Complete : intervalExcluded 2 w1384U :=
  intervalExcluded_join _ _ _ _ w1383Complete w1384Window (by decide +kernel)
theorem gap_at_least_three_w1384 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1384U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1384Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1384PrimeQ
#print axioms w1384Window
#print axioms gap_at_least_three_w1384
end Erdos287
