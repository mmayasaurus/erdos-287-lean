module
public import W832
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w833P : Nat := 21423799
def w833H : Nat := w833P^464
def w833N : Nat := 6*w833H
def w833Q : Nat := w833N+1
def w833U : Nat := 13590*(w833N/5000)
private theorem w833BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w833BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w833BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w833BasePrime36067 : Nat.Prime 36067 := by norm_num
private theorem w833BasePrime21423799 : Nat.Prime 21423799 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,3),(11,1),(36067,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w833BasePrime2 | exact w833BasePrime3 | exact w833BasePrime11 | exact w833BasePrime36067
  · decide +kernel
theorem w833PrimeP : w833P.Prime := w833BasePrime21423799
theorem w833PrimeQ : w833Q.Prime :=
  prime_power_pocklington_fast w833P 464 w833Q 2 w833PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w833Window : intervalExcluded (w833N+1) w833U :=
  prime_power_adjacent_window w833P 463 w833Q w833N w833U 16 2
    w833PrimeP w833PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w833Complete : intervalExcluded 2 w833U :=
  intervalExcluded_join _ _ _ _ w832Complete w833Window (by decide +kernel)
theorem gap_at_least_three_w833 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w833U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w833Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w833PrimeQ
#print axioms w833Window
#print axioms gap_at_least_three_w833
end Erdos287
