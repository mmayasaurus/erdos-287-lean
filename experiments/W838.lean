module
public import W837
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w838P : Nat := 23154277
def w838H : Nat := w838P^462
def w838N : Nat := 4*w838H
def w838Q : Nat := w838N+1
def w838U : Nat := 13590*(w838N/5000)
private theorem w838BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w838BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w838BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w838BasePrime6563 : Nat.Prime 6563 := by norm_num
private theorem w838BasePrime1929523 : Nat.Prime 1929523 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,2),(6563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w838BasePrime2 | exact w838BasePrime3 | exact w838BasePrime7 | exact w838BasePrime6563
  · decide +kernel
private theorem w838BasePrime23154277 : Nat.Prime 23154277 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(1929523,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w838BasePrime2 | exact w838BasePrime3 | exact w838BasePrime1929523
  · decide +kernel
theorem w838PrimeP : w838P.Prime := w838BasePrime23154277
theorem w838PrimeQ : w838Q.Prime :=
  prime_power_pocklington_fast w838P 462 w838Q 2 w838PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w838Window : intervalExcluded (w838N+1) w838U :=
  prime_power_adjacent_window w838P 461 w838Q w838N w838U 10 2
    w838PrimeP w838PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w838Complete : intervalExcluded 2 w838U :=
  intervalExcluded_join _ _ _ _ w837Complete w838Window (by decide +kernel)
theorem gap_at_least_three_w838 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w838U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w838Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w838PrimeQ
#print axioms w838Window
#print axioms gap_at_least_three_w838
end Erdos287
