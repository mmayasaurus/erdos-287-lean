module
public import W554
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w555P : Nat := 1201593769
def w555H : Nat := w555P^369
def w555N : Nat := 4*w555H
def w555Q : Nat := w555N+1
def w555U : Nat := 13590*(w555N/5000)
private theorem w555BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w555BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w555BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w555BasePrime495707 : Nat.Prime 495707 := by norm_num
private theorem w555BasePrime1201593769 : Nat.Prime 1201593769 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(101,1),(495707,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w555BasePrime2 | exact w555BasePrime3 | exact w555BasePrime101 | exact w555BasePrime495707
  · decide +kernel
theorem w555PrimeP : w555P.Prime := w555BasePrime1201593769
theorem w555PrimeQ : w555Q.Prime :=
  prime_power_pocklington_fast w555P 369 w555Q 2 w555PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w555Window : intervalExcluded (w555N+1) w555U :=
  prime_power_adjacent_window w555P 368 w555Q w555N w555U 10 2
    w555PrimeP w555PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w555Complete : intervalExcluded 2 w555U :=
  intervalExcluded_join _ _ _ _ w554Complete w555Window (by decide +kernel)
theorem gap_at_least_three_w555 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w555U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w555Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w555PrimeQ
#print axioms w555Window
#print axioms gap_at_least_three_w555
end Erdos287
