module
public import W755
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w756P : Nat := 2528621
def w756H : Nat := w756P^529
def w756N : Nat := 4*w756H
def w756Q : Nat := w756N-1
def w756U : Nat := 13590*(w756Q/5000)
private theorem w756BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w756BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w756BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w756BasePrime239 : Nat.Prime 239 := by norm_num
private theorem w756BasePrime2528621 : Nat.Prime 2528621 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(23,2),(239,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w756BasePrime2 | exact w756BasePrime5 | exact w756BasePrime23 | exact w756BasePrime239
  · decide +kernel
theorem w756PrimeP : w756P.Prime := w756BasePrime2528621
theorem w756PrimeQ : w756Q.Prime :=
  companion_pair_pocklington w756P 529 w756Q w756N 3 11255 w756PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w756Window : intervalExcluded (w756Q+1) w756U :=
  prime_power_adjacent_window_both w756Q 0 w756P 528 w756Q w756U 2 10
    w756PrimeQ w756PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w756Complete : intervalExcluded 2 w756U :=
  intervalExcluded_join _ _ _ _ w755Complete w756Window (by decide +kernel)
theorem gap_at_least_three_w756 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w756U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w756Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w756PrimeQ
#print axioms w756Window
#print axioms gap_at_least_three_w756
end Erdos287
