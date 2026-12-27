module
public import W924
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w925P : Nat := 434314931
def w925H : Nat := w925P^396
def w925N : Nat := 2*w925H
def w925Q : Nat := w925N-1
def w925U : Nat := 13590*(w925Q/5000)
private theorem w925BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w925BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w925BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w925BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w925BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w925BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w925BasePrime434314931 : Nat.Prime 434314931 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,2),(59,1),(83,1),(181,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w925BasePrime2 | exact w925BasePrime5 | exact w925BasePrime7 | exact w925BasePrime59 | exact w925BasePrime83 | exact w925BasePrime181
  · decide +kernel
theorem w925PrimeP : w925P.Prime := w925BasePrime434314931
theorem w925PrimeQ : w925Q.Prime :=
  companion_pair_pocklington w925P 396 w925Q w925N 15 11365 w925PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w925Window : intervalExcluded (w925Q+1) w925U :=
  prime_power_adjacent_window_both w925Q 0 w925P 395 w925Q w925U 2 5
    w925PrimeQ w925PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w925Complete : intervalExcluded 2 w925U :=
  intervalExcluded_join _ _ _ _ w924Complete w925Window (by decide +kernel)
theorem gap_at_least_three_w925 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w925U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w925Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w925PrimeQ
#print axioms w925Window
#print axioms gap_at_least_three_w925
end Erdos287
