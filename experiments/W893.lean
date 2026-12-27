module
public import W892
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w893P : Nat := 22006060631
def w893H : Nat := w893P^330
def w893N : Nat := 2*w893H
def w893Q : Nat := w893N-1
def w893U : Nat := 13590*(w893Q/5000)
private theorem w893BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w893BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w893BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w893BasePrime1877 : Nat.Prime 1877 := by norm_num
private theorem w893BasePrime195401 : Nat.Prime 195401 := by norm_num
private theorem w893BasePrime2200606063 : Nat.Prime 2200606063 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(1877,1),(195401,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w893BasePrime2 | exact w893BasePrime3 | exact w893BasePrime1877 | exact w893BasePrime195401
  · decide +kernel
private theorem w893BasePrime22006060631 : Nat.Prime 22006060631 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(2200606063,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w893BasePrime2 | exact w893BasePrime5 | exact w893BasePrime2200606063
  · decide +kernel
theorem w893PrimeP : w893P.Prime := w893BasePrime22006060631
theorem w893PrimeQ : w893Q.Prime :=
  companion_pair_pocklington w893P 330 w893Q w893N 15 11340 w893PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w893Window : intervalExcluded (w893Q+1) w893U :=
  prime_power_adjacent_window_both w893Q 0 w893P 329 w893Q w893U 2 5
    w893PrimeQ w893PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w893Complete : intervalExcluded 2 w893U :=
  intervalExcluded_join _ _ _ _ w892Complete w893Window (by decide +kernel)
theorem gap_at_least_three_w893 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w893U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w893Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w893PrimeQ
#print axioms w893Window
#print axioms gap_at_least_three_w893
end Erdos287
