module
public import W731
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w732P : Nat := 37260922291
def w732H : Nat := w732P^320
def w732N : Nat := 8*w732H
def w732Q : Nat := w732N-1
def w732U : Nat := 13590*(w732Q/5000)
private theorem w732BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w732BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w732BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w732BasePrime631 : Nat.Prime 631 := by norm_num
private theorem w732BasePrime61511 : Nat.Prime 61511 := by norm_num
private theorem w732BasePrime1968353 : Nat.Prime 1968353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(61511,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w732BasePrime2 | exact w732BasePrime61511
  · decide +kernel
private theorem w732BasePrime37260922291 : Nat.Prime 37260922291 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(631,1),(1968353,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w732BasePrime2 | exact w732BasePrime3 | exact w732BasePrime5 | exact w732BasePrime631 | exact w732BasePrime1968353
  · decide +kernel
theorem w732PrimeP : w732P.Prime := w732BasePrime37260922291
theorem w732PrimeQ : w732Q.Prime :=
  companion_pair_pocklington w732P 320 w732Q w732N 3 11242 w732PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w732Window : intervalExcluded (w732Q+1) w732U :=
  prime_power_adjacent_window_both w732Q 0 w732P 319 w732Q w732U 2 21
    w732PrimeQ w732PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w732Complete : intervalExcluded 2 w732U :=
  intervalExcluded_join _ _ _ _ w731Complete w732Window (by decide +kernel)
theorem gap_at_least_three_w732 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w732U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w732Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w732PrimeQ
#print axioms w732Window
#print axioms gap_at_least_three_w732
end Erdos287
