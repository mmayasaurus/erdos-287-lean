module
public import W1212
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1213P : Nat := 27141859859
def w1213H : Nat := w1213P^333
def w1213N : Nat := 6*w1213H
def w1213Q : Nat := w1213N-1
def w1213U : Nat := 13590*(w1213Q/5000)
private theorem w1213BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1213BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1213BasePrime179 : Nat.Prime 179 := by norm_num
private theorem w1213BasePrime1009 : Nat.Prime 1009 := by norm_num
private theorem w1213BasePrime2591 : Nat.Prime 2591 := by norm_num
private theorem w1213BasePrime27141859859 : Nat.Prime 27141859859 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(29,1),(179,1),(1009,1),(2591,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1213BasePrime2 | exact w1213BasePrime29 | exact w1213BasePrime179 | exact w1213BasePrime1009 | exact w1213BasePrime2591
  · decide +kernel
theorem w1213PrimeP : w1213P.Prime := w1213BasePrime27141859859
theorem w1213PrimeQ : w1213Q.Prime :=
  companion_pair_pocklington w1213P 333 w1213Q w1213N 3 11546 w1213PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1213Window : intervalExcluded (w1213Q+1) w1213U :=
  prime_power_adjacent_window_both w1213Q 0 w1213P 332 w1213Q w1213U 2 16
    w1213PrimeQ w1213PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1213Complete : intervalExcluded 2 w1213U :=
  intervalExcluded_join _ _ _ _ w1212Complete w1213Window (by decide +kernel)
theorem gap_at_least_three_w1213 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1213U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1213Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1213PrimeQ
#print axioms w1213Window
#print axioms gap_at_least_three_w1213
end Erdos287
