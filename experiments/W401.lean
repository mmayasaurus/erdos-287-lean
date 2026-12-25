module
public import W400
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w401P : Nat := 121929229
def w401H : Nat := w401P^411
def w401N : Nat := 2*w401H
def w401Q : Nat := w401N-1
def w401U : Nat := 13590*(w401Q/5000)
private theorem w401BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w401BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w401BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w401BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w401BasePrime7331 : Nat.Prime 7331 := by norm_num
private theorem w401BasePrime3386923 : Nat.Prime 3386923 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,1),(7,1),(11,1),(7331,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w401BasePrime2 | exact w401BasePrime3 | exact w401BasePrime7 | exact w401BasePrime11 | exact w401BasePrime7331
  · decide +kernel
private theorem w401BasePrime121929229 : Nat.Prime 121929229 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,2),(3386923,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w401BasePrime2 | exact w401BasePrime3 | exact w401BasePrime3386923
  · decide +kernel
theorem w401PrimeP : w401P.Prime := w401BasePrime121929229
theorem w401PrimeQ : w401Q.Prime :=
  companion_pair_pocklington w401P 411 w401Q w401N 3 11043 w401PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w401Window : intervalExcluded (w401Q+1) w401U :=
  prime_power_adjacent_window_both w401Q 0 w401P 410 w401Q w401U 2 5
    w401PrimeQ w401PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w401Complete : intervalExcluded 2 w401U :=
  intervalExcluded_join _ _ _ _ w400Complete w401Window (by decide +kernel)
theorem gap_at_least_three_w401 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w401U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w401Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w401PrimeQ
#print axioms w401Window
#print axioms gap_at_least_three_w401
end Erdos287
