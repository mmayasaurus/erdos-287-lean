module
public import W813
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w814P : Nat := 34361083
def w814H : Nat := w814P^451
def w814N : Nat := 2*w814H
def w814Q : Nat := w814N-1
def w814U : Nat := 13590*(w814Q/5000)
private theorem w814BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w814BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w814BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w814BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w814BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w814BasePrime463 : Nat.Prime 463 := by norm_num
private theorem w814BasePrime34361083 : Nat.Prime 34361083 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(7,1),(19,1),(31,1),(463,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w814BasePrime2 | exact w814BasePrime3 | exact w814BasePrime7 | exact w814BasePrime19 | exact w814BasePrime31 | exact w814BasePrime463
  · decide +kernel
theorem w814PrimeP : w814P.Prime := w814BasePrime34361083
theorem w814PrimeQ : w814Q.Prime :=
  companion_pair_pocklington w814P 451 w814Q w814N 3 11293 w814PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w814Window : intervalExcluded (w814Q+1) w814U :=
  prime_power_adjacent_window_both w814Q 0 w814P 450 w814Q w814U 2 5
    w814PrimeQ w814PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w814Complete : intervalExcluded 2 w814U :=
  intervalExcluded_join _ _ _ _ w813Complete w814Window (by decide +kernel)
theorem gap_at_least_three_w814 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w814U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w814Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w814PrimeQ
#print axioms w814Window
#print axioms gap_at_least_three_w814
end Erdos287
