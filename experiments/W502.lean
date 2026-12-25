module
public import W501
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w502P : Nat := 21920321
def w502H : Nat := w502P^455
def w502N : Nat := 4*w502H
def w502Q : Nat := w502N-1
def w502U : Nat := 13590*(w502Q/5000)
private theorem w502BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w502BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w502BasePrime68501 : Nat.Prime 68501 := by norm_num
private theorem w502BasePrime21920321 : Nat.Prime 21920321 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(5,1),(68501,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w502BasePrime2 | exact w502BasePrime5 | exact w502BasePrime68501
  · decide +kernel
theorem w502PrimeP : w502P.Prime := w502BasePrime21920321
theorem w502PrimeQ : w502Q.Prime :=
  companion_pair_pocklington w502P 455 w502Q w502N 3 11099 w502PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w502Window : intervalExcluded (w502Q+1) w502U :=
  prime_power_adjacent_window_both w502Q 0 w502P 454 w502Q w502U 2 10
    w502PrimeQ w502PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w502Complete : intervalExcluded 2 w502U :=
  intervalExcluded_join _ _ _ _ w501Complete w502Window (by decide +kernel)
theorem gap_at_least_three_w502 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w502U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w502Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w502PrimeQ
#print axioms w502Window
#print axioms gap_at_least_three_w502
end Erdos287
