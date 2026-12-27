module
public import W871
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w872P : Nat := 12164661163
def w872H : Nat := w872P^338
def w872N : Nat := 6*w872H
def w872Q : Nat := w872N-1
def w872U : Nat := 13590*(w872Q/5000)
private theorem w872BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w872BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w872BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w872BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w872BasePrime3089 : Nat.Prime 3089 := by norm_num
private theorem w872BasePrime12164661163 : Nat.Prime 12164661163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,6),(37,1),(73,1),(3089,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w872BasePrime2 | exact w872BasePrime3 | exact w872BasePrime37 | exact w872BasePrime73 | exact w872BasePrime3089
  · decide +kernel
theorem w872PrimeP : w872P.Prime := w872BasePrime12164661163
theorem w872PrimeQ : w872Q.Prime :=
  companion_pair_pocklington w872P 338 w872Q w872N 3 11328 w872PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w872Window : intervalExcluded (w872Q+1) w872U :=
  prime_power_adjacent_window_both w872Q 0 w872P 337 w872Q w872U 2 16
    w872PrimeQ w872PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w872Complete : intervalExcluded 2 w872U :=
  intervalExcluded_join _ _ _ _ w871Complete w872Window (by decide +kernel)
theorem gap_at_least_three_w872 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w872U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w872Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w872PrimeQ
#print axioms w872Window
#print axioms gap_at_least_three_w872
end Erdos287
