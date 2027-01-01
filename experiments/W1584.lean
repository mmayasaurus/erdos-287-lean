module
public import W1583
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1584P : Nat := 1136892199
def w1584H : Nat := w1584P^391
def w1584N : Nat := 4*w1584H
def w1584Q : Nat := w1584N+1
def w1584U : Nat := 13590*(w1584N/5000)
private theorem w1584BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1584BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1584BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1584BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1584BasePrime355501 : Nat.Prime 355501 := by norm_num
private theorem w1584BasePrime1136892199 : Nat.Prime 1136892199 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13,1),(41,1),(355501,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1584BasePrime2 | exact w1584BasePrime3 | exact w1584BasePrime13 | exact w1584BasePrime41 | exact w1584BasePrime355501
  · decide +kernel
theorem w1584PrimeP : w1584P.Prime := w1584BasePrime1136892199
theorem w1584PrimeQ : w1584Q.Prime :=
  prime_power_pocklington_fast w1584P 391 w1584Q 2 w1584PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1584Window : intervalExcluded (w1584N+1) w1584U :=
  prime_power_adjacent_window w1584P 390 w1584Q w1584N w1584U 10 2
    w1584PrimeP w1584PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1584Complete : intervalExcluded 2 w1584U :=
  intervalExcluded_join _ _ _ _ w1583Complete w1584Window (by decide +kernel)
theorem gap_at_least_three_w1584 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1584U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1584Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1584PrimeQ
#print axioms w1584Window
#print axioms gap_at_least_three_w1584
end Erdos287
