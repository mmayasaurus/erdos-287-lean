module
public import W1419
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1420P : Nat := 12476953
def w1420H : Nat := w1420P^495
def w1420N : Nat := 4*w1420H
def w1420Q : Nat := w1420N+1
def w1420U : Nat := 13590*(w1420N/5000)
private theorem w1420BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1420BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1420BasePrime173291 : Nat.Prime 173291 := by norm_num
private theorem w1420BasePrime12476953 : Nat.Prime 12476953 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(173291,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1420BasePrime2 | exact w1420BasePrime3 | exact w1420BasePrime173291
  · decide +kernel
theorem w1420PrimeP : w1420P.Prime := w1420BasePrime12476953
theorem w1420PrimeQ : w1420Q.Prime :=
  prime_power_pocklington_fast w1420P 495 w1420Q 2 w1420PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1420Window : intervalExcluded (w1420N+1) w1420U :=
  prime_power_adjacent_window w1420P 494 w1420Q w1420N w1420U 10 2
    w1420PrimeP w1420PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1420Complete : intervalExcluded 2 w1420U :=
  intervalExcluded_join _ _ _ _ w1419Complete w1420Window (by decide +kernel)
theorem gap_at_least_three_w1420 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1420U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1420Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1420PrimeQ
#print axioms w1420Window
#print axioms gap_at_least_three_w1420
end Erdos287
