module
public import W1003
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1004P : Nat := 43107077557
def w1004H : Nat := w1004P^323
def w1004N : Nat := 6*w1004H
def w1004Q : Nat := w1004N+1
def w1004U : Nat := 13590*(w1004N/5000)
private theorem w1004BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1004BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1004BasePrime2243 : Nat.Prime 2243 := by norm_num
private theorem w1004BasePrime177949 : Nat.Prime 177949 := by norm_num
private theorem w1004BasePrime43107077557 : Nat.Prime 43107077557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(2243,1),(177949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1004BasePrime2 | exact w1004BasePrime3 | exact w1004BasePrime2243 | exact w1004BasePrime177949
  · decide +kernel
theorem w1004PrimeP : w1004P.Prime := w1004BasePrime43107077557
theorem w1004PrimeQ : w1004Q.Prime :=
  prime_power_pocklington_fast w1004P 323 w1004Q 2 w1004PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1004Window : intervalExcluded (w1004N+1) w1004U :=
  prime_power_adjacent_window w1004P 322 w1004Q w1004N w1004U 16 2
    w1004PrimeP w1004PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1004Complete : intervalExcluded 2 w1004U :=
  intervalExcluded_join _ _ _ _ w1003Complete w1004Window (by decide +kernel)
theorem gap_at_least_three_w1004 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1004U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1004Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1004PrimeQ
#print axioms w1004Window
#print axioms gap_at_least_three_w1004
end Erdos287
