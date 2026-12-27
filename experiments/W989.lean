module
public import W988
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w989P : Nat := 24041657
def w989H : Nat := w989P^465
def w989N : Nat := 6*w989H
def w989Q : Nat := w989N+1
def w989U : Nat := 13590*(w989N/5000)
private theorem w989BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w989BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w989BasePrime28351 : Nat.Prime 28351 := by norm_num
private theorem w989BasePrime3005207 : Nat.Prime 3005207 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(53,1),(28351,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w989BasePrime2 | exact w989BasePrime53 | exact w989BasePrime28351
  · decide +kernel
private theorem w989BasePrime24041657 : Nat.Prime 24041657 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(3005207,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w989BasePrime2 | exact w989BasePrime3005207
  · decide +kernel
theorem w989PrimeP : w989P.Prime := w989BasePrime24041657
theorem w989PrimeQ : w989Q.Prime :=
  prime_power_pocklington_fast w989P 465 w989Q 2 w989PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w989Window : intervalExcluded (w989N+1) w989U :=
  prime_power_adjacent_window w989P 464 w989Q w989N w989U 16 2
    w989PrimeP w989PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w989Complete : intervalExcluded 2 w989U :=
  intervalExcluded_join _ _ _ _ w988Complete w989Window (by decide +kernel)
theorem gap_at_least_three_w989 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w989U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w989Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w989PrimeQ
#print axioms w989Window
#print axioms gap_at_least_three_w989
end Erdos287
