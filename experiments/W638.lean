module
public import W637
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w638P : Nat := 26262959227
def w638H : Nat := w638P^323
def w638N : Nat := 4*w638H
def w638Q : Nat := w638N+1
def w638U : Nat := 13590*(w638N/5000)
private theorem w638BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w638BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w638BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w638BasePrime389 : Nat.Prime 389 := by norm_num
private theorem w638BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w638BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w638BasePrime1627 : Nat.Prime 1627 := by norm_num
private theorem w638BasePrime1607477 : Nat.Prime 1607477 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(19,1),(1627,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w638BasePrime2 | exact w638BasePrime13 | exact w638BasePrime19 | exact w638BasePrime1627
  · decide +kernel
private theorem w638BasePrime26262959227 : Nat.Prime 26262959227 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(389,1),(1607477,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w638BasePrime2 | exact w638BasePrime3 | exact w638BasePrime7 | exact w638BasePrime389 | exact w638BasePrime1607477
  · decide +kernel
theorem w638PrimeP : w638P.Prime := w638BasePrime26262959227
theorem w638PrimeQ : w638Q.Prime :=
  prime_power_pocklington_fast w638P 323 w638Q 2 w638PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w638Window : intervalExcluded (w638N+1) w638U :=
  prime_power_adjacent_window w638P 322 w638Q w638N w638U 10 2
    w638PrimeP w638PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w638Complete : intervalExcluded 2 w638U :=
  intervalExcluded_join _ _ _ _ w637Complete w638Window (by decide +kernel)
theorem gap_at_least_three_w638 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w638U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w638Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w638PrimeQ
#print axioms w638Window
#print axioms gap_at_least_three_w638
end Erdos287
