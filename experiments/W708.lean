module
public import W707
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w708P : Nat := 22617194158213
def w708H : Nat := w708P^253
def w708N : Nat := 6*w708H
def w708Q : Nat := w708N+1
def w708U : Nat := 13590*(w708N/5000)
private theorem w708BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w708BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w708BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w708BasePrime227 : Nat.Prime 227 := by norm_num
private theorem w708BasePrime929 : Nat.Prime 929 := by norm_num
private theorem w708BasePrime151483 : Nat.Prime 151483 := by norm_num
private theorem w708BasePrime22617194158213 : Nat.Prime 22617194158213 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(59,1),(227,1),(929,1),(151483,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w708BasePrime2 | exact w708BasePrime3 | exact w708BasePrime59 | exact w708BasePrime227 | exact w708BasePrime929 | exact w708BasePrime151483
  · decide +kernel
theorem w708PrimeP : w708P.Prime := w708BasePrime22617194158213
theorem w708PrimeQ : w708Q.Prime :=
  prime_power_pocklington_fast w708P 253 w708Q 2 w708PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w708Window : intervalExcluded (w708N+1) w708U :=
  prime_power_adjacent_window w708P 252 w708Q w708N w708U 16 2
    w708PrimeP w708PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w708Complete : intervalExcluded 2 w708U :=
  intervalExcluded_join _ _ _ _ w707Complete w708Window (by decide +kernel)
theorem gap_at_least_three_w708 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w708U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w708Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w708PrimeQ
#print axioms w708Window
#print axioms gap_at_least_three_w708
end Erdos287
