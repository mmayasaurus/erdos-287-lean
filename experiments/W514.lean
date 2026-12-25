module
public import W513
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w514P : Nat := 8013581
def w514H : Nat := w514P^484
def w514N : Nat := 6*w514H
def w514Q : Nat := w514N+1
def w514U : Nat := 13590*(w514N/5000)
private theorem w514BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w514BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w514BasePrime400679 : Nat.Prime 400679 := by norm_num
private theorem w514BasePrime8013581 : Nat.Prime 8013581 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(400679,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w514BasePrime2 | exact w514BasePrime5 | exact w514BasePrime400679
  · decide +kernel
theorem w514PrimeP : w514P.Prime := w514BasePrime8013581
theorem w514PrimeQ : w514Q.Prime :=
  prime_power_pocklington_fast w514P 484 w514Q 2 w514PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w514Window : intervalExcluded (w514N+1) w514U :=
  prime_power_adjacent_window w514P 483 w514Q w514N w514U 16 2
    w514PrimeP w514PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w514Complete : intervalExcluded 2 w514U :=
  intervalExcluded_join _ _ _ _ w513Complete w514Window (by decide +kernel)
theorem gap_at_least_three_w514 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w514U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w514Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w514PrimeQ
#print axioms w514Window
#print axioms gap_at_least_three_w514
end Erdos287
