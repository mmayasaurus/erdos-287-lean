module
public import W804
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w805P : Nat := 11168167189
def w805H : Nat := w805P^338
def w805N : Nat := 8*w805H
def w805Q : Nat := w805N-1
def w805U : Nat := 13590*(w805Q/5000)
private theorem w805BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w805BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w805BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w805BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w805BasePrime77447 : Nat.Prime 77447 := by norm_num
private theorem w805BasePrime11168167189 : Nat.Prime 11168167189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(61,1),(197,1),(77447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w805BasePrime2 | exact w805BasePrime3 | exact w805BasePrime61 | exact w805BasePrime197 | exact w805BasePrime77447
  · decide +kernel
theorem w805PrimeP : w805P.Prime := w805BasePrime11168167189
theorem w805PrimeQ : w805Q.Prime :=
  companion_pair_pocklington w805P 338 w805Q w805N 3 11286 w805PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w805Window : intervalExcluded (w805Q+1) w805U :=
  prime_power_adjacent_window_both w805Q 0 w805P 337 w805Q w805U 2 21
    w805PrimeQ w805PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w805Complete : intervalExcluded 2 w805U :=
  intervalExcluded_join _ _ _ _ w804Complete w805Window (by decide +kernel)
theorem gap_at_least_three_w805 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w805U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w805Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w805PrimeQ
#print axioms w805Window
#print axioms gap_at_least_three_w805
end Erdos287
