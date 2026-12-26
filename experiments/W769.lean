module
public import W768
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w769P : Nat := 42112338179
def w769H : Nat := w769P^319
def w769N : Nat := 2*w769H
def w769Q : Nat := w769N+1
def w769U : Nat := 13590*(w769N/5000)
private theorem w769BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w769BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w769BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w769BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w769BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w769BasePrime1033 : Nat.Prime 1033 := by norm_num
private theorem w769BasePrime1549501 : Nat.Prime 1549501 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,2),(3,1),(5,3),(1033,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w769BasePrime2 | exact w769BasePrime3 | exact w769BasePrime5 | exact w769BasePrime1033
  · decide +kernel
private theorem w769BasePrime42112338179 : Nat.Prime 42112338179 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(107,1),(127,1),(1549501,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w769BasePrime2 | exact w769BasePrime107 | exact w769BasePrime127 | exact w769BasePrime1549501
  · decide +kernel
theorem w769PrimeP : w769P.Prime := w769BasePrime42112338179
theorem w769PrimeQ : w769Q.Prime :=
  prime_power_pocklington_fast w769P 319 w769Q 2 w769PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w769Window : intervalExcluded (w769N+1) w769U :=
  prime_power_adjacent_window w769P 318 w769Q w769N w769U 5 2
    w769PrimeP w769PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w769Complete : intervalExcluded 2 w769U :=
  intervalExcluded_join _ _ _ _ w768Complete w769Window (by decide +kernel)
theorem gap_at_least_three_w769 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w769U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w769Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w769PrimeQ
#print axioms w769Window
#print axioms gap_at_least_three_w769
end Erdos287
