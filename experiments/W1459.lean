module
public import W1458
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1459P : Nat := 3642782152973
def w1459H : Nat := w1459P^280
def w1459N : Nat := 6*w1459H
def w1459Q : Nat := w1459N+1
def w1459U : Nat := 13590*(w1459N/5000)
private theorem w1459BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1459BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1459BasePrime75553 : Nat.Prime 75553 := by norm_num
private theorem w1459BasePrime709043 : Nat.Prime 709043 := by norm_num
private theorem w1459BasePrime3642782152973 : Nat.Prime 3642782152973 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(17,1),(75553,1),(709043,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1459BasePrime2 | exact w1459BasePrime17 | exact w1459BasePrime75553 | exact w1459BasePrime709043
  · decide +kernel
theorem w1459PrimeP : w1459P.Prime := w1459BasePrime3642782152973
theorem w1459PrimeQ : w1459Q.Prime :=
  prime_power_pocklington_fast w1459P 280 w1459Q 2 w1459PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1459Window : intervalExcluded (w1459N+1) w1459U :=
  prime_power_adjacent_window w1459P 279 w1459Q w1459N w1459U 16 2
    w1459PrimeP w1459PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1459Complete : intervalExcluded 2 w1459U :=
  intervalExcluded_join _ _ _ _ w1458Complete w1459Window (by decide +kernel)
theorem gap_at_least_three_w1459 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1459U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1459Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1459PrimeQ
#print axioms w1459Window
#print axioms gap_at_least_three_w1459
end Erdos287
