module
public import W1637
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1638P : Nat := 6884829713
def w1638H : Nat := w1638P^361
def w1638N : Nat := 2*w1638H
def w1638Q : Nat := w1638N+1
def w1638U : Nat := 13590*(w1638N/5000)
private theorem w1638BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1638BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w1638BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1638BasePrime5783 : Nat.Prime 5783 := by norm_num
private theorem w1638BasePrime1642373 : Nat.Prime 1642373 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(71,1),(5783,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1638BasePrime2 | exact w1638BasePrime71 | exact w1638BasePrime5783
  · decide +kernel
private theorem w1638BasePrime3284747 : Nat.Prime 3284747 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1642373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1638BasePrime2 | exact w1638BasePrime1642373
  · decide +kernel
private theorem w1638BasePrime6884829713 : Nat.Prime 6884829713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(131,1),(3284747,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1638BasePrime2 | exact w1638BasePrime131 | exact w1638BasePrime3284747
  · decide +kernel
theorem w1638PrimeP : w1638P.Prime := w1638BasePrime6884829713
theorem w1638PrimeQ : w1638Q.Prime :=
  prime_power_pocklington_fast w1638P 361 w1638Q 2 w1638PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1638Window : intervalExcluded (w1638N+1) w1638U :=
  prime_power_adjacent_window w1638P 360 w1638Q w1638N w1638U 5 2
    w1638PrimeP w1638PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1638Complete : intervalExcluded 2 w1638U :=
  intervalExcluded_join _ _ _ _ w1637Complete w1638Window (by decide +kernel)
theorem gap_at_least_three_w1638 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1638U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1638Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1638PrimeQ
#print axioms w1638Window
#print axioms gap_at_least_three_w1638
end Erdos287
