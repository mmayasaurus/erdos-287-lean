module
public import W1575
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1576P : Nat := 22810663
def w1576H : Nat := w1576P^481
def w1576N : Nat := 4*w1576H
def w1576Q : Nat := w1576N+1
def w1576U : Nat := 13590*(w1576N/5000)
private theorem w1576BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1576BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1576BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1576BasePrime269 : Nat.Prime 269 := by norm_num
private theorem w1576BasePrime673 : Nat.Prime 673 := by norm_num
private theorem w1576BasePrime22810663 : Nat.Prime 22810663 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(7,1),(269,1),(673,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1576BasePrime2 | exact w1576BasePrime3 | exact w1576BasePrime7 | exact w1576BasePrime269 | exact w1576BasePrime673
  · decide +kernel
theorem w1576PrimeP : w1576P.Prime := w1576BasePrime22810663
theorem w1576PrimeQ : w1576Q.Prime :=
  prime_power_pocklington_fast w1576P 481 w1576Q 2 w1576PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1576Window : intervalExcluded (w1576N+1) w1576U :=
  prime_power_adjacent_window w1576P 480 w1576Q w1576N w1576U 10 2
    w1576PrimeP w1576PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1576Complete : intervalExcluded 2 w1576U :=
  intervalExcluded_join _ _ _ _ w1575Complete w1576Window (by decide +kernel)
theorem gap_at_least_three_w1576 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1576U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1576Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1576PrimeQ
#print axioms w1576Window
#print axioms gap_at_least_three_w1576
end Erdos287
