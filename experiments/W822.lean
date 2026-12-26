module
public import W821
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w822P : Nat := 3552713
def w822H : Nat := w822P^519
def w822N : Nat := 6*w822H
def w822Q : Nat := w822N+1
def w822U : Nat := 13590*(w822N/5000)
private theorem w822BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w822BasePrime444089 : Nat.Prime 444089 := by norm_num
private theorem w822BasePrime3552713 : Nat.Prime 3552713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(444089,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w822BasePrime2 | exact w822BasePrime444089
  · decide +kernel
theorem w822PrimeP : w822P.Prime := w822BasePrime3552713
theorem w822PrimeQ : w822Q.Prime :=
  prime_power_pocklington_fast w822P 519 w822Q 2 w822PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w822Window : intervalExcluded (w822N+1) w822U :=
  prime_power_adjacent_window w822P 518 w822Q w822N w822U 16 2
    w822PrimeP w822PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w822Complete : intervalExcluded 2 w822U :=
  intervalExcluded_join _ _ _ _ w821Complete w822Window (by decide +kernel)
theorem gap_at_least_three_w822 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w822U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w822Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w822PrimeQ
#print axioms w822Window
#print axioms gap_at_least_three_w822
end Erdos287
