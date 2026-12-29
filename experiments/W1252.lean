module
public import W1251
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1252P : Nat := 4403803
def w1252H : Nat := w1252P^524
def w1252N : Nat := 6*w1252H
def w1252Q : Nat := w1252N+1
def w1252U : Nat := 13590*(w1252N/5000)
private theorem w1252BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1252BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1252BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1252BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1252BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1252BasePrime4403803 : Nat.Prime 4403803 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,2),(43,1),(101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1252BasePrime2 | exact w1252BasePrime3 | exact w1252BasePrime13 | exact w1252BasePrime43 | exact w1252BasePrime101
  · decide +kernel
theorem w1252PrimeP : w1252P.Prime := w1252BasePrime4403803
theorem w1252PrimeQ : w1252Q.Prime :=
  prime_power_pocklington_fast w1252P 524 w1252Q 2 w1252PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1252Window : intervalExcluded (w1252N+1) w1252U :=
  prime_power_adjacent_window w1252P 523 w1252Q w1252N w1252U 16 2
    w1252PrimeP w1252PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1252Complete : intervalExcluded 2 w1252U :=
  intervalExcluded_join _ _ _ _ w1251Complete w1252Window (by decide +kernel)
theorem gap_at_least_three_w1252 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1252U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1252Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1252PrimeQ
#print axioms w1252Window
#print axioms gap_at_least_three_w1252
end Erdos287
