module
public import W1118
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1119P : Nat := 379514357
def w1119H : Nat := w1119P^403
def w1119N : Nat := 2*w1119H
def w1119Q : Nat := w1119N+1
def w1119U : Nat := 13590*(w1119N/5000)
private theorem w1119BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1119BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1119BasePrime727 : Nat.Prime 727 := by norm_num
private theorem w1119BasePrime10039 : Nat.Prime 10039 := by norm_num
private theorem w1119BasePrime379514357 : Nat.Prime 379514357 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(727,1),(10039,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1119BasePrime2 | exact w1119BasePrime13 | exact w1119BasePrime727 | exact w1119BasePrime10039
  · decide +kernel
theorem w1119PrimeP : w1119P.Prime := w1119BasePrime379514357
theorem w1119PrimeQ : w1119Q.Prime :=
  prime_power_pocklington_fast w1119P 403 w1119Q 2 w1119PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1119Window : intervalExcluded (w1119N+1) w1119U :=
  prime_power_adjacent_window w1119P 402 w1119Q w1119N w1119U 5 2
    w1119PrimeP w1119PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1119Complete : intervalExcluded 2 w1119U :=
  intervalExcluded_join _ _ _ _ w1118Complete w1119Window (by decide +kernel)
theorem gap_at_least_three_w1119 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1119U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1119Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1119PrimeQ
#print axioms w1119Window
#print axioms gap_at_least_three_w1119
end Erdos287
