module
public import W329
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w330P : Nat := 20348129
def w330H : Nat := w330P^453
def w330N : Nat := 2*w330H
def w330Q : Nat := w330N+1
def w330U : Nat := 13590*(w330N/5000)
private theorem w330BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w330BasePrime635879 : Nat.Prime 635879 := by norm_num
private theorem w330BasePrime20348129 : Nat.Prime 20348129 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(635879,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w330BasePrime2 | exact w330BasePrime635879
  · decide +kernel
theorem w330PrimeP : w330P.Prime := w330BasePrime20348129
theorem w330PrimeQ : w330Q.Prime :=
  prime_power_pocklington_fast w330P 453 w330Q 2 w330PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w330Window : intervalExcluded (w330N+1) w330U :=
  prime_power_adjacent_window w330P 452 w330Q w330N w330U 5 2
    w330PrimeP w330PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w330Complete : intervalExcluded 2 w330U :=
  intervalExcluded_join _ _ _ _ w329Complete w330Window (by decide +kernel)
theorem gap_at_least_three_w330 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w330U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w330Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w330PrimeQ
#print axioms w330Window
#print axioms gap_at_least_three_w330
end Erdos287
