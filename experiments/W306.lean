module
public import W305
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w306P : Nat := 9166565412769
def w306H : Nat := w306P^255
def w306N : Nat := 4*w306H
def w306Q : Nat := w306N+1
def w306U : Nat := 13590*(w306N/5000)
private theorem w306BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w306BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w306BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w306BasePrime619 : Nat.Prime 619 := by norm_num
private theorem w306BasePrime653 : Nat.Prime 653 := by norm_num
private theorem w306BasePrime809 : Nat.Prime 809 := by norm_num
private theorem w306BasePrime2113109 : Nat.Prime 2113109 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(653,1),(809,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w306BasePrime2 | exact w306BasePrime653 | exact w306BasePrime809
  · decide +kernel
private theorem w306BasePrime9166565412769 : Nat.Prime 9166565412769 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,5),(3,1),(73,1),(619,1),(2113109,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w306BasePrime2 | exact w306BasePrime3 | exact w306BasePrime73 | exact w306BasePrime619 | exact w306BasePrime2113109
  · decide +kernel
theorem w306PrimeP : w306P.Prime := w306BasePrime9166565412769
theorem w306PrimeQ : w306Q.Prime :=
  prime_power_pocklington_fast w306P 255 w306Q 2 w306PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w306Window : intervalExcluded (w306N+1) w306U :=
  prime_power_adjacent_window w306P 254 w306Q w306N w306U 10 2
    w306PrimeP w306PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w306Complete : intervalExcluded 2 w306U :=
  intervalExcluded_join _ _ _ _ w305Complete w306Window (by decide +kernel)
theorem gap_at_least_three_w306 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w306U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w306Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w306PrimeQ
#print axioms w306Window
#print axioms gap_at_least_three_w306
end Erdos287
