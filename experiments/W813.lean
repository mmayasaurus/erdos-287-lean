module
public import W812
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w813P : Nat := 2057159881031
def w813H : Nat := w813P^276
def w813N : Nat := 2*w813H
def w813Q : Nat := w813N-1
def w813U : Nat := 13590*(w813Q/5000)
private theorem w813BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w813BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w813BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w813BasePrime24091 : Nat.Prime 24091 := by norm_num
private theorem w813BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w813BasePrime3191 : Nat.Prime 3191 := by norm_num
private theorem w813BasePrime1423187 : Nat.Prime 1423187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(223,1),(3191,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w813BasePrime2 | exact w813BasePrime223 | exact w813BasePrime3191
  · decide +kernel
private theorem w813BasePrime205715988103 : Nat.Prime 205715988103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(24091,1),(1423187,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w813BasePrime2 | exact w813BasePrime3 | exact w813BasePrime24091 | exact w813BasePrime1423187
  · decide +kernel
private theorem w813BasePrime2057159881031 : Nat.Prime 2057159881031 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(205715988103,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w813BasePrime2 | exact w813BasePrime5 | exact w813BasePrime205715988103
  · decide +kernel
theorem w813PrimeP : w813P.Prime := w813BasePrime2057159881031
theorem w813PrimeQ : w813Q.Prime :=
  companion_pair_pocklington w813P 276 w813Q w813N 9 11292 w813PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w813Window : intervalExcluded (w813Q+1) w813U :=
  prime_power_adjacent_window_both w813Q 0 w813P 275 w813Q w813U 2 5
    w813PrimeQ w813PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w813Complete : intervalExcluded 2 w813U :=
  intervalExcluded_join _ _ _ _ w812Complete w813Window (by decide +kernel)
theorem gap_at_least_three_w813 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w813U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w813Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w813PrimeQ
#print axioms w813Window
#print axioms gap_at_least_three_w813
end Erdos287
