module
public import W1515
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1516P : Nat := 207888119
def w1516H : Nat := w1516P^424
def w1516N : Nat := 6*w1516H
def w1516Q : Nat := w1516N+1
def w1516U : Nat := 13590*(w1516N/5000)
private theorem w1516BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1516BasePrime421 : Nat.Prime 421 := by norm_num
private theorem w1516BasePrime123449 : Nat.Prime 123449 := by norm_num
private theorem w1516BasePrime103944059 : Nat.Prime 103944059 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(421,1),(123449,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1516BasePrime2 | exact w1516BasePrime421 | exact w1516BasePrime123449
  · decide +kernel
private theorem w1516BasePrime207888119 : Nat.Prime 207888119 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=41) (factorization:=[(2,1),(103944059,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1516BasePrime2 | exact w1516BasePrime103944059
  · decide +kernel
theorem w1516PrimeP : w1516P.Prime := w1516BasePrime207888119
theorem w1516PrimeQ : w1516Q.Prime :=
  prime_power_pocklington_fast w1516P 424 w1516Q 2 w1516PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1516Window : intervalExcluded (w1516N+1) w1516U :=
  prime_power_adjacent_window w1516P 423 w1516Q w1516N w1516U 16 2
    w1516PrimeP w1516PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1516Complete : intervalExcluded 2 w1516U :=
  intervalExcluded_join _ _ _ _ w1515Complete w1516Window (by decide +kernel)
theorem gap_at_least_three_w1516 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1516U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1516Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1516PrimeQ
#print axioms w1516Window
#print axioms gap_at_least_three_w1516
end Erdos287
