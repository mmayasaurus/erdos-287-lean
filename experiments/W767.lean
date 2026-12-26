module
public import W766
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w767P : Nat := 1710307063
def w767H : Nat := w767P^367
def w767N : Nat := 4*w767H
def w767Q : Nat := w767N+1
def w767U : Nat := 13590*(w767N/5000)
private theorem w767BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w767BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w767BasePrime281 : Nat.Prime 281 := by norm_num
private theorem w767BasePrime37571 : Nat.Prime 37571 := by norm_num
private theorem w767BasePrime1710307063 : Nat.Prime 1710307063 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,4),(281,1),(37571,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w767BasePrime2 | exact w767BasePrime3 | exact w767BasePrime281 | exact w767BasePrime37571
  · decide +kernel
theorem w767PrimeP : w767P.Prime := w767BasePrime1710307063
theorem w767PrimeQ : w767Q.Prime :=
  prime_power_pocklington_fast w767P 367 w767Q 2 w767PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w767Window : intervalExcluded (w767N+1) w767U :=
  prime_power_adjacent_window w767P 366 w767Q w767N w767U 10 2
    w767PrimeP w767PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w767Complete : intervalExcluded 2 w767U :=
  intervalExcluded_join _ _ _ _ w766Complete w767Window (by decide +kernel)
theorem gap_at_least_three_w767 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w767U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w767Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w767PrimeQ
#print axioms w767Window
#print axioms gap_at_least_three_w767
end Erdos287
