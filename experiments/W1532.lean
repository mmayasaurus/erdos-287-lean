module
public import W1531
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1532P : Nat := 519794021
def w1532H : Nat := w1532P^405
def w1532N : Nat := 6*w1532H
def w1532Q : Nat := w1532N+1
def w1532U : Nat := 13590*(w1532N/5000)
private theorem w1532BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1532BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1532BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1532BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1532BasePrime59473 : Nat.Prime 59473 := by norm_num
private theorem w1532BasePrime519794021 : Nat.Prime 519794021 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(19,1),(23,1),(59473,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1532BasePrime2 | exact w1532BasePrime5 | exact w1532BasePrime19 | exact w1532BasePrime23 | exact w1532BasePrime59473
  · decide +kernel
theorem w1532PrimeP : w1532P.Prime := w1532BasePrime519794021
theorem w1532PrimeQ : w1532Q.Prime :=
  prime_power_pocklington_fast w1532P 405 w1532Q 2 w1532PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1532Window : intervalExcluded (w1532N+1) w1532U :=
  prime_power_adjacent_window w1532P 404 w1532Q w1532N w1532U 16 2
    w1532PrimeP w1532PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1532Complete : intervalExcluded 2 w1532U :=
  intervalExcluded_join _ _ _ _ w1531Complete w1532Window (by decide +kernel)
theorem gap_at_least_three_w1532 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1532U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1532Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1532PrimeQ
#print axioms w1532Window
#print axioms gap_at_least_three_w1532
end Erdos287
