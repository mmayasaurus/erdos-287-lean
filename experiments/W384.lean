module
public import W383
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w384P : Nat := 5443567
def w384H : Nat := w384P^493
def w384N : Nat := 6*w384H
def w384Q : Nat := w384N-1
def w384U : Nat := 13590*(w384Q/5000)
private theorem w384BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w384BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w384BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w384BasePrime6089 : Nat.Prime 6089 := by norm_num
private theorem w384BasePrime5443567 : Nat.Prime 5443567 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(149,1),(6089,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w384BasePrime2 | exact w384BasePrime3 | exact w384BasePrime149 | exact w384BasePrime6089
  · decide +kernel
theorem w384PrimeP : w384P.Prime := w384BasePrime5443567
theorem w384PrimeQ : w384Q.Prime :=
  companion_pair_pocklington w384P 493 w384Q w384N 4 11036 w384PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w384Window : intervalExcluded (w384Q+1) w384U :=
  prime_power_adjacent_window_both w384Q 0 w384P 492 w384Q w384U 2 16
    w384PrimeQ w384PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w384Complete : intervalExcluded 2 w384U :=
  intervalExcluded_join _ _ _ _ w383Complete w384Window (by decide +kernel)
theorem gap_at_least_three_w384 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w384U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w384Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w384PrimeQ
#print axioms w384Window
#print axioms gap_at_least_three_w384
end Erdos287
