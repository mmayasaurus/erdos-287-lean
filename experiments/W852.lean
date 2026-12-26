module
public import W851
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w852P : Nat := 20954377
def w852H : Nat := w852P^465
def w852N : Nat := 4*w852H
def w852Q : Nat := w852N+1
def w852U : Nat := 13590*(w852N/5000)
private theorem w852BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w852BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w852BasePrime3593 : Nat.Prime 3593 := by norm_num
private theorem w852BasePrime20954377 : Nat.Prime 20954377 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,6),(3593,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w852BasePrime2 | exact w852BasePrime3 | exact w852BasePrime3593
  · decide +kernel
theorem w852PrimeP : w852P.Prime := w852BasePrime20954377
theorem w852PrimeQ : w852Q.Prime :=
  prime_power_pocklington_fast w852P 465 w852Q 2 w852PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w852Window : intervalExcluded (w852N+1) w852U :=
  prime_power_adjacent_window w852P 464 w852Q w852N w852U 10 2
    w852PrimeP w852PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w852Complete : intervalExcluded 2 w852U :=
  intervalExcluded_join _ _ _ _ w851Complete w852Window (by decide +kernel)
theorem gap_at_least_three_w852 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w852U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w852Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w852PrimeQ
#print axioms w852Window
#print axioms gap_at_least_three_w852
end Erdos287
