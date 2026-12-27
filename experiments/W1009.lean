module
public import W1008
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1009P : Nat := 174347339
def w1009H : Nat := w1009P^417
def w1009N : Nat := 2*w1009H
def w1009Q : Nat := w1009N+1
def w1009U : Nat := 13590*(w1009N/5000)
private theorem w1009BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1009BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1009BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1009BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1009BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1009BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1009BasePrime7924879 : Nat.Prime 7924879 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,4),(13,1),(53,1),(71,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1009BasePrime2 | exact w1009BasePrime3 | exact w1009BasePrime13 | exact w1009BasePrime53 | exact w1009BasePrime71
  · decide +kernel
private theorem w1009BasePrime174347339 : Nat.Prime 174347339 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,1),(7924879,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1009BasePrime2 | exact w1009BasePrime11 | exact w1009BasePrime7924879
  · decide +kernel
theorem w1009PrimeP : w1009P.Prime := w1009BasePrime174347339
theorem w1009PrimeQ : w1009Q.Prime :=
  prime_power_pocklington_fast w1009P 417 w1009Q 2 w1009PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1009Window : intervalExcluded (w1009N+1) w1009U :=
  prime_power_adjacent_window w1009P 416 w1009Q w1009N w1009U 5 2
    w1009PrimeP w1009PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1009Complete : intervalExcluded 2 w1009U :=
  intervalExcluded_join _ _ _ _ w1008Complete w1009Window (by decide +kernel)
theorem gap_at_least_three_w1009 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1009U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1009Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1009PrimeQ
#print axioms w1009Window
#print axioms gap_at_least_three_w1009
end Erdos287
