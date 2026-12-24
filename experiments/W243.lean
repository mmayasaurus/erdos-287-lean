module
public import W242
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w243P : Nat := 356995646107
def w243H : Nat := w243P^285
def w243N : Nat := 6*w243H
def w243Q : Nat := w243N-1
def w243U : Nat := 13590*(w243Q/5000)
private theorem w243BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w243BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w243BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w243BasePrime52999 : Nat.Prime 52999 := by norm_num
private theorem w243BasePrime102059 : Nat.Prime 102059 := by norm_num
private theorem w243BasePrime356995646107 : Nat.Prime 356995646107 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(52999,1),(102059,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w243BasePrime2 | exact w243BasePrime3 | exact w243BasePrime11 | exact w243BasePrime52999 | exact w243BasePrime102059
  · decide +kernel
theorem w243PrimeP : w243P.Prime := w243BasePrime356995646107
theorem w243PrimeQ : w243Q.Prime :=
  companion_pair_pocklington w243P 285 w243Q w243N 4 10942 w243PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w243Window : intervalExcluded (w243Q+1) w243U :=
  prime_power_adjacent_window_both w243Q 0 w243P 284 w243Q w243U 2 16
    w243PrimeQ w243PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w243Complete : intervalExcluded 2 w243U :=
  intervalExcluded_join _ _ _ _ w242Complete w243Window (by decide +kernel)
theorem gap_at_least_three_w243 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w243U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w243Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w243PrimeQ
#print axioms w243Window
#print axioms gap_at_least_three_w243
end Erdos287
