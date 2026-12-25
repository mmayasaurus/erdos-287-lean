module
public import W399
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w400P : Nat := 29320483
def w400H : Nat := w400P^445
def w400N : Nat := 6*w400H
def w400Q : Nat := w400N+1
def w400U : Nat := 13590*(w400N/5000)
private theorem w400BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w400BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w400BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w400BasePrime157637 : Nat.Prime 157637 := by norm_num
private theorem w400BasePrime29320483 : Nat.Prime 29320483 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(31,1),(157637,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w400BasePrime2 | exact w400BasePrime3 | exact w400BasePrime31 | exact w400BasePrime157637
  · decide +kernel
theorem w400PrimeP : w400P.Prime := w400BasePrime29320483
theorem w400PrimeQ : w400Q.Prime :=
  prime_power_pocklington_fast w400P 445 w400Q 2 w400PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w400Window : intervalExcluded (w400N+1) w400U :=
  prime_power_adjacent_window w400P 444 w400Q w400N w400U 16 2
    w400PrimeP w400PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w400Complete : intervalExcluded 2 w400U :=
  intervalExcluded_join _ _ _ _ w399Complete w400Window (by decide +kernel)
theorem gap_at_least_three_w400 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w400U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w400Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w400PrimeQ
#print axioms w400Window
#print axioms gap_at_least_three_w400
end Erdos287
