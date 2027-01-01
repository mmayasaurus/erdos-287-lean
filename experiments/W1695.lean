module
public import W1694
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1695P : Nat := 1158477647
def w1695H : Nat := w1695P^393
def w1695N : Nat := 6*w1695H
def w1695Q : Nat := w1695N+1
def w1695U : Nat := 13590*(w1695N/5000)
private theorem w1695BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1695BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1695BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1695BasePrime88339 : Nat.Prime 88339 := by norm_num
private theorem w1695BasePrime1158477647 : Nat.Prime 1158477647 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(79,1),(83,1),(88339,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1695BasePrime2 | exact w1695BasePrime79 | exact w1695BasePrime83 | exact w1695BasePrime88339
  · decide +kernel
theorem w1695PrimeP : w1695P.Prime := w1695BasePrime1158477647
theorem w1695PrimeQ : w1695Q.Prime :=
  prime_power_pocklington_fast w1695P 393 w1695Q 2 w1695PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1695Window : intervalExcluded (w1695N+1) w1695U :=
  prime_power_adjacent_window w1695P 392 w1695Q w1695N w1695U 16 2
    w1695PrimeP w1695PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1695Complete : intervalExcluded 2 w1695U :=
  intervalExcluded_join _ _ _ _ w1694Complete w1695Window (by decide +kernel)
theorem gap_at_least_three_w1695 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1695U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1695Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1695PrimeQ
#print axioms w1695Window
#print axioms gap_at_least_three_w1695
end Erdos287
