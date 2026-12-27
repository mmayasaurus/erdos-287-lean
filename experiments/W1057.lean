module
public import W1056
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1057P : Nat := 7286449
def w1057H : Nat := w1057P^502
def w1057N : Nat := 6*w1057H
def w1057Q : Nat := w1057N+1
def w1057U : Nat := 13590*(w1057N/5000)
private theorem w1057BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1057BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1057BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1057BasePrime11677 : Nat.Prime 11677 := by norm_num
private theorem w1057BasePrime7286449 : Nat.Prime 7286449 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=31) (factorization:=[(2,4),(3,1),(13,1),(11677,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1057BasePrime2 | exact w1057BasePrime3 | exact w1057BasePrime13 | exact w1057BasePrime11677
  · decide +kernel
theorem w1057PrimeP : w1057P.Prime := w1057BasePrime7286449
theorem w1057PrimeQ : w1057Q.Prime :=
  prime_power_pocklington_fast w1057P 502 w1057Q 2 w1057PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1057Window : intervalExcluded (w1057N+1) w1057U :=
  prime_power_adjacent_window w1057P 501 w1057Q w1057N w1057U 16 2
    w1057PrimeP w1057PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1057Complete : intervalExcluded 2 w1057U :=
  intervalExcluded_join _ _ _ _ w1056Complete w1057Window (by decide +kernel)
theorem gap_at_least_three_w1057 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1057U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1057Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1057PrimeQ
#print axioms w1057Window
#print axioms gap_at_least_three_w1057
end Erdos287
