module
public import W303
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w304P : Nat := 2767634897
def w304H : Nat := w304P^350
def w304N : Nat := 6*w304H
def w304Q : Nat := w304N-1
def w304U : Nat := 13590*(w304Q/5000)
private theorem w304BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w304BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w304BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w304BasePrime25153 : Nat.Prime 25153 := by norm_num
private theorem w304BasePrime2767634897 : Nat.Prime 2767634897 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(13,1),(23,2),(25153,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w304BasePrime2 | exact w304BasePrime13 | exact w304BasePrime23 | exact w304BasePrime25153
  · decide +kernel
theorem w304PrimeP : w304P.Prime := w304BasePrime2767634897
theorem w304PrimeQ : w304Q.Prime :=
  companion_pair_pocklington w304P 350 w304Q w304N 3 10982 w304PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w304Window : intervalExcluded (w304Q+1) w304U :=
  prime_power_adjacent_window_both w304Q 0 w304P 349 w304Q w304U 2 16
    w304PrimeQ w304PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w304Complete : intervalExcluded 2 w304U :=
  intervalExcluded_join _ _ _ _ w303Complete w304Window (by decide +kernel)
theorem gap_at_least_three_w304 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w304U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w304Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w304PrimeQ
#print axioms w304Window
#print axioms gap_at_least_three_w304
end Erdos287
