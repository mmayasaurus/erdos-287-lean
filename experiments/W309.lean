module
public import W308
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w309P : Nat := 19138709
def w309H : Nat := w309P^454
def w309N : Nat := 6*w309H
def w309Q : Nat := w309N+1
def w309U : Nat := 13590*(w309N/5000)
private theorem w309BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w309BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w309BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w309BasePrime30671 : Nat.Prime 30671 := by norm_num
private theorem w309BasePrime4784677 : Nat.Prime 4784677 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(13,1),(30671,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w309BasePrime2 | exact w309BasePrime3 | exact w309BasePrime13 | exact w309BasePrime30671
  · decide +kernel
private theorem w309BasePrime19138709 : Nat.Prime 19138709 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(4784677,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w309BasePrime2 | exact w309BasePrime4784677
  · decide +kernel
theorem w309PrimeP : w309P.Prime := w309BasePrime19138709
theorem w309PrimeQ : w309Q.Prime :=
  prime_power_pocklington_fast w309P 454 w309Q 2 w309PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w309Window : intervalExcluded (w309N+1) w309U :=
  prime_power_adjacent_window w309P 453 w309Q w309N w309U 16 2
    w309PrimeP w309PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w309Complete : intervalExcluded 2 w309U :=
  intervalExcluded_join _ _ _ _ w308Complete w309Window (by decide +kernel)
theorem gap_at_least_three_w309 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w309U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w309Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w309PrimeQ
#print axioms w309Window
#print axioms gap_at_least_three_w309
end Erdos287
