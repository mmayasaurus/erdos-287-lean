module
public import W1036
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1037P : Nat := 1685902451
def w1037H : Nat := w1037P^373
def w1037N : Nat := 6*w1037H
def w1037Q : Nat := w1037N+1
def w1037U : Nat := 13590*(w1037N/5000)
private theorem w1037BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1037BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1037BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1037BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1037BasePrime8117 : Nat.Prime 8117 := by norm_num
private theorem w1037BasePrime1087679 : Nat.Prime 1087679 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(67,1),(8117,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1037BasePrime2 | exact w1037BasePrime67 | exact w1037BasePrime8117
  · decide +kernel
private theorem w1037BasePrime1685902451 : Nat.Prime 1685902451 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,2),(31,1),(1087679,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1037BasePrime2 | exact w1037BasePrime5 | exact w1037BasePrime31 | exact w1037BasePrime1087679
  · decide +kernel
theorem w1037PrimeP : w1037P.Prime := w1037BasePrime1685902451
theorem w1037PrimeQ : w1037Q.Prime :=
  prime_power_pocklington_fast w1037P 373 w1037Q 2 w1037PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1037Window : intervalExcluded (w1037N+1) w1037U :=
  prime_power_adjacent_window w1037P 372 w1037Q w1037N w1037U 16 2
    w1037PrimeP w1037PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1037Complete : intervalExcluded 2 w1037U :=
  intervalExcluded_join _ _ _ _ w1036Complete w1037Window (by decide +kernel)
theorem gap_at_least_three_w1037 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1037U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1037Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1037PrimeQ
#print axioms w1037Window
#print axioms gap_at_least_three_w1037
end Erdos287
