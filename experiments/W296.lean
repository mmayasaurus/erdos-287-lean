module
public import W295
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w296P : Nat := 29769133
def w296H : Nat := w296P^442
def w296N : Nat := 6*w296H
def w296Q : Nat := w296N-1
def w296U : Nat := 13590*(w296Q/5000)
private theorem w296BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w296BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w296BasePrime179 : Nat.Prime 179 := by norm_num
private theorem w296BasePrime13859 : Nat.Prime 13859 := by norm_num
private theorem w296BasePrime29769133 : Nat.Prime 29769133 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(179,1),(13859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w296BasePrime2 | exact w296BasePrime3 | exact w296BasePrime179 | exact w296BasePrime13859
  · decide +kernel
theorem w296PrimeP : w296P.Prime := w296BasePrime29769133
theorem w296PrimeQ : w296Q.Prime :=
  companion_pair_pocklington w296P 442 w296Q w296N 3 10978 w296PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w296Window : intervalExcluded (w296Q+1) w296U :=
  prime_power_adjacent_window_both w296Q 0 w296P 441 w296Q w296U 2 16
    w296PrimeQ w296PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w296Complete : intervalExcluded 2 w296U :=
  intervalExcluded_join _ _ _ _ w295Complete w296Window (by decide +kernel)
theorem gap_at_least_three_w296 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w296U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w296Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w296PrimeQ
#print axioms w296Window
#print axioms gap_at_least_three_w296
end Erdos287
