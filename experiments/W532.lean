module
public import W531
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w532P : Nat := 8467271
def w532H : Nat := w532P^483
def w532N : Nat := 2*w532H
def w532Q : Nat := w532N+1
def w532U : Nat := 13590*(w532N/5000)
private theorem w532BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w532BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w532BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w532BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w532BasePrime1657 : Nat.Prime 1657 := by norm_num
private theorem w532BasePrime8467271 : Nat.Prime 8467271 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(7,1),(73,1),(1657,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w532BasePrime2 | exact w532BasePrime5 | exact w532BasePrime7 | exact w532BasePrime73 | exact w532BasePrime1657
  · decide +kernel
theorem w532PrimeP : w532P.Prime := w532BasePrime8467271
theorem w532PrimeQ : w532Q.Prime :=
  prime_power_pocklington_fast w532P 483 w532Q 2 w532PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w532Window : intervalExcluded (w532N+1) w532U :=
  prime_power_adjacent_window w532P 482 w532Q w532N w532U 5 2
    w532PrimeP w532PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w532Complete : intervalExcluded 2 w532U :=
  intervalExcluded_join _ _ _ _ w531Complete w532Window (by decide +kernel)
theorem gap_at_least_three_w532 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w532U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w532Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w532PrimeQ
#print axioms w532Window
#print axioms gap_at_least_three_w532
end Erdos287
