module
public import W1611
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1614P : Nat := 26250137
def w1614H : Nat := w1614P^478
def w1614N : Nat := 4*w1614H
def w1614Q : Nat := w1614N+1
def w1614U : Nat := 13590*(w1614N/5000)
private theorem w1614BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1614BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1614BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w1614BasePrime941 : Nat.Prime 941 := by norm_num
private theorem w1614BasePrime26250137 : Nat.Prime 26250137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(11,1),(317,1),(941,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1614BasePrime2 | exact w1614BasePrime11 | exact w1614BasePrime317 | exact w1614BasePrime941
  · decide +kernel
theorem w1614PrimeP : w1614P.Prime := w1614BasePrime26250137
theorem w1614PrimeQ : w1614Q.Prime :=
  prime_power_pocklington_fast w1614P 478 w1614Q 2 w1614PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1614Window : intervalExcluded (w1614N+1) w1614U :=
  prime_power_adjacent_window w1614P 477 w1614Q w1614N w1614U 10 2
    w1614PrimeP w1614PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1614Complete : intervalExcluded 2 w1614U :=
  intervalExcluded_join _ _ _ _ w1611Complete w1614Window (by decide +kernel)
theorem gap_at_least_three_w1614 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1614U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1614Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1614PrimeQ
#print axioms w1614Window
#print axioms gap_at_least_three_w1614
end Erdos287
