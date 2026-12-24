module
public import W292
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w293P : Nat := 59135003
def w293H : Nat := w293P^425
def w293N : Nat := 6*w293H
def w293Q : Nat := w293N-1
def w293U : Nat := 13590*(w293Q/5000)
private theorem w293BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w293BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w293BasePrime389 : Nat.Prime 389 := by norm_num
private theorem w293BasePrime2621 : Nat.Prime 2621 := by norm_num
private theorem w293BasePrime59135003 : Nat.Prime 59135003 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(29,1),(389,1),(2621,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w293BasePrime2 | exact w293BasePrime29 | exact w293BasePrime389 | exact w293BasePrime2621
  · decide +kernel
theorem w293PrimeP : w293P.Prime := w293BasePrime59135003
theorem w293PrimeQ : w293Q.Prime :=
  companion_pair_pocklington w293P 425 w293Q w293N 3 10977 w293PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w293Window : intervalExcluded (w293Q+1) w293U :=
  prime_power_adjacent_window_both w293Q 0 w293P 424 w293Q w293U 2 16
    w293PrimeQ w293PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w293Complete : intervalExcluded 2 w293U :=
  intervalExcluded_join _ _ _ _ w292Complete w293Window (by decide +kernel)
theorem gap_at_least_three_w293 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w293U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w293Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w293PrimeQ
#print axioms w293Window
#print axioms gap_at_least_three_w293
end Erdos287
