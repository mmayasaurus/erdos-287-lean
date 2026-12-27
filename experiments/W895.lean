module
public import W894
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w895P : Nat := 30984638942503
def w895H : Nat := w895P^253
def w895N : Nat := 6*w895H
def w895Q : Nat := w895N-1
def w895U : Nat := 13590*(w895Q/5000)
private theorem w895BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w895BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w895BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w895BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w895BasePrime15809 : Nat.Prime 15809 := by norm_num
private theorem w895BasePrime818687 : Nat.Prime 818687 := by norm_num
private theorem w895BasePrime30984638942503 : Nat.Prime 30984638942503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,2),(7,1),(19,1),(15809,1),(818687,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w895BasePrime2 | exact w895BasePrime3 | exact w895BasePrime7 | exact w895BasePrime19 | exact w895BasePrime15809 | exact w895BasePrime818687
  · decide +kernel
theorem w895PrimeP : w895P.Prime := w895BasePrime30984638942503
theorem w895PrimeQ : w895Q.Prime :=
  companion_pair_pocklington w895P 253 w895Q w895N 3 11343 w895PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w895Window : intervalExcluded (w895Q+1) w895U :=
  prime_power_adjacent_window_both w895Q 0 w895P 252 w895Q w895U 2 16
    w895PrimeQ w895PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w895Complete : intervalExcluded 2 w895U :=
  intervalExcluded_join _ _ _ _ w894Complete w895Window (by decide +kernel)
theorem gap_at_least_three_w895 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w895U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w895Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w895PrimeQ
#print axioms w895Window
#print axioms gap_at_least_three_w895
end Erdos287
