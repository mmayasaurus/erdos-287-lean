module
public import W1039
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1040P : Nat := 445522901
def w1040H : Nat := w1040P^398
def w1040N : Nat := 6*w1040H
def w1040Q : Nat := w1040N+1
def w1040U : Nat := 13590*(w1040N/5000)
private theorem w1040BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1040BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1040BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1040BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w1040BasePrime2671 : Nat.Prime 2671 := by norm_num
private theorem w1040BasePrime4455229 : Nat.Prime 4455229 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,2),(3,1),(139,1),(2671,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1040BasePrime2 | exact w1040BasePrime3 | exact w1040BasePrime139 | exact w1040BasePrime2671
  · decide +kernel
private theorem w1040BasePrime445522901 : Nat.Prime 445522901 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(4455229,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1040BasePrime2 | exact w1040BasePrime5 | exact w1040BasePrime4455229
  · decide +kernel
theorem w1040PrimeP : w1040P.Prime := w1040BasePrime445522901
theorem w1040PrimeQ : w1040Q.Prime :=
  prime_power_pocklington_fast w1040P 398 w1040Q 2 w1040PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1040Window : intervalExcluded (w1040N+1) w1040U :=
  prime_power_adjacent_window w1040P 397 w1040Q w1040N w1040U 16 2
    w1040PrimeP w1040PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1040Complete : intervalExcluded 2 w1040U :=
  intervalExcluded_join _ _ _ _ w1039Complete w1040Window (by decide +kernel)
theorem gap_at_least_three_w1040 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1040U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1040Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1040PrimeQ
#print axioms w1040Window
#print axioms gap_at_least_three_w1040
end Erdos287
