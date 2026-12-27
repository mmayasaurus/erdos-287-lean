module
public import W922
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w923P : Nat := 11274427
def w923H : Nat := w923P^485
def w923N : Nat := 2*w923H
def w923Q : Nat := w923N-1
def w923U : Nat := 13590*(w923Q/5000)
private theorem w923BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w923BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w923BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w923BasePrime15277 : Nat.Prime 15277 := by norm_num
private theorem w923BasePrime11274427 : Nat.Prime 11274427 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(41,1),(15277,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w923BasePrime2 | exact w923BasePrime3 | exact w923BasePrime41 | exact w923BasePrime15277
  · decide +kernel
theorem w923PrimeP : w923P.Prime := w923BasePrime11274427
theorem w923PrimeQ : w923Q.Prime :=
  companion_pair_pocklington w923P 485 w923Q w923N 3 11364 w923PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w923Window : intervalExcluded (w923Q+1) w923U :=
  prime_power_adjacent_window_both w923Q 0 w923P 484 w923Q w923U 2 5
    w923PrimeQ w923PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w923Complete : intervalExcluded 2 w923U :=
  intervalExcluded_join _ _ _ _ w922Complete w923Window (by decide +kernel)
theorem gap_at_least_three_w923 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w923U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w923Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w923PrimeQ
#print axioms w923Window
#print axioms gap_at_least_three_w923
end Erdos287
