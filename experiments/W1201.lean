module
public import W1200
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1201P : Nat := 3016753
def w1201H : Nat := w1201P^536
def w1201N : Nat := 6*w1201H
def w1201Q : Nat := w1201N+1
def w1201U : Nat := 13590*(w1201N/5000)
private theorem w1201BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1201BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1201BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1201BasePrime3697 : Nat.Prime 3697 := by norm_num
private theorem w1201BasePrime3016753 : Nat.Prime 3016753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(17,1),(3697,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1201BasePrime2 | exact w1201BasePrime3 | exact w1201BasePrime17 | exact w1201BasePrime3697
  · decide +kernel
theorem w1201PrimeP : w1201P.Prime := w1201BasePrime3016753
theorem w1201PrimeQ : w1201Q.Prime :=
  prime_power_pocklington_fast w1201P 536 w1201Q 2 w1201PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1201Window : intervalExcluded (w1201N+1) w1201U :=
  prime_power_adjacent_window w1201P 535 w1201Q w1201N w1201U 16 2
    w1201PrimeP w1201PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1201Complete : intervalExcluded 2 w1201U :=
  intervalExcluded_join _ _ _ _ w1200Complete w1201Window (by decide +kernel)
theorem gap_at_least_three_w1201 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1201U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1201Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1201PrimeQ
#print axioms w1201Window
#print axioms gap_at_least_three_w1201
end Erdos287
