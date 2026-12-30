module
public import W1348
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1349P : Nat := 7112124259
def w1349H : Nat := w1349P^355
def w1349N : Nat := 4*w1349H
def w1349Q : Nat := w1349N+1
def w1349U : Nat := 13590*(w1349N/5000)
private theorem w1349BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1349BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1349BasePrime977 : Nat.Prime 977 := by norm_num
private theorem w1349BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1349BasePrime12907 : Nat.Prime 12907 := by norm_num
private theorem w1349BasePrime1213259 : Nat.Prime 1213259 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(47,1),(12907,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1349BasePrime2 | exact w1349BasePrime47 | exact w1349BasePrime12907
  · decide +kernel
private theorem w1349BasePrime7112124259 : Nat.Prime 7112124259 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(977,1),(1213259,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1349BasePrime2 | exact w1349BasePrime3 | exact w1349BasePrime977 | exact w1349BasePrime1213259
  · decide +kernel
theorem w1349PrimeP : w1349P.Prime := w1349BasePrime7112124259
theorem w1349PrimeQ : w1349Q.Prime :=
  prime_power_pocklington_fast w1349P 355 w1349Q 2 w1349PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1349Window : intervalExcluded (w1349N+1) w1349U :=
  prime_power_adjacent_window w1349P 354 w1349Q w1349N w1349U 10 2
    w1349PrimeP w1349PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1349Complete : intervalExcluded 2 w1349U :=
  intervalExcluded_join _ _ _ _ w1348Complete w1349Window (by decide +kernel)
theorem gap_at_least_three_w1349 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1349U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1349Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1349PrimeQ
#print axioms w1349Window
#print axioms gap_at_least_three_w1349
end Erdos287
