module
public import W1414
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1415P : Nat := 80728510003
def w1415H : Nat := w1415P^322
def w1415N : Nat := 4*w1415H
def w1415Q : Nat := w1415N+1
def w1415U : Nat := 13590*(w1415N/5000)
private theorem w1415BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1415BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1415BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1415BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1415BasePrime566659 : Nat.Prime 566659 := by norm_num
private theorem w1415BasePrime36266177 : Nat.Prime 36266177 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(566659,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1415BasePrime2 | exact w1415BasePrime566659
  · decide +kernel
private theorem w1415BasePrime80728510003 : Nat.Prime 80728510003 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(53,1),(36266177,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1415BasePrime2 | exact w1415BasePrime3 | exact w1415BasePrime7 | exact w1415BasePrime53 | exact w1415BasePrime36266177
  · decide +kernel
theorem w1415PrimeP : w1415P.Prime := w1415BasePrime80728510003
theorem w1415PrimeQ : w1415Q.Prime :=
  prime_power_pocklington_fast w1415P 322 w1415Q 2 w1415PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1415Window : intervalExcluded (w1415N+1) w1415U :=
  prime_power_adjacent_window w1415P 321 w1415Q w1415N w1415U 10 2
    w1415PrimeP w1415PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1415Complete : intervalExcluded 2 w1415U :=
  intervalExcluded_join _ _ _ _ w1414Complete w1415Window (by decide +kernel)
theorem gap_at_least_three_w1415 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1415U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1415Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1415PrimeQ
#print axioms w1415Window
#print axioms gap_at_least_three_w1415
end Erdos287
