module
public import W330
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w331P : Nat := 28645651
def w331H : Nat := w331P^444
def w331N : Nat := 2*w331H
def w331Q : Nat := w331N-1
def w331U : Nat := 13590*(w331Q/5000)
private theorem w331BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w331BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w331BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w331BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w331BasePrime643 : Nat.Prime 643 := by norm_num
private theorem w331BasePrime28645651 : Nat.Prime 28645651 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,4),(5,2),(11,1),(643,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w331BasePrime2 | exact w331BasePrime3 | exact w331BasePrime5 | exact w331BasePrime11 | exact w331BasePrime643
  · decide +kernel
theorem w331PrimeP : w331P.Prime := w331BasePrime28645651
theorem w331PrimeQ : w331Q.Prime :=
  companion_pair_pocklington w331P 444 w331Q w331N 15 11001 w331PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w331Window : intervalExcluded (w331Q+1) w331U :=
  prime_power_adjacent_window_both w331Q 0 w331P 443 w331Q w331U 2 5
    w331PrimeQ w331PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w331Complete : intervalExcluded 2 w331U :=
  intervalExcluded_join _ _ _ _ w330Complete w331Window (by decide +kernel)
theorem gap_at_least_three_w331 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w331U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w331Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w331PrimeQ
#print axioms w331Window
#print axioms gap_at_least_three_w331
end Erdos287
