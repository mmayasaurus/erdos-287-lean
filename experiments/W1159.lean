module
public import W1158
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1159P : Nat := 7443067187
def w1159H : Nat := w1159P^351
def w1159N : Nat := 6*w1159H
def w1159Q : Nat := w1159N+1
def w1159U : Nat := 13590*(w1159N/5000)
private theorem w1159BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1159BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1159BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1159BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1159BasePrime44983 : Nat.Prime 44983 := by norm_num
private theorem w1159BasePrime100581989 : Nat.Prime 100581989 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(43,1),(44983,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1159BasePrime2 | exact w1159BasePrime13 | exact w1159BasePrime43 | exact w1159BasePrime44983
  · decide +kernel
private theorem w1159BasePrime7443067187 : Nat.Prime 7443067187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(37,1),(100581989,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1159BasePrime2 | exact w1159BasePrime37 | exact w1159BasePrime100581989
  · decide +kernel
theorem w1159PrimeP : w1159P.Prime := w1159BasePrime7443067187
theorem w1159PrimeQ : w1159Q.Prime :=
  prime_power_pocklington_fast w1159P 351 w1159Q 2 w1159PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1159Window : intervalExcluded (w1159N+1) w1159U :=
  prime_power_adjacent_window w1159P 350 w1159Q w1159N w1159U 16 2
    w1159PrimeP w1159PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1159Complete : intervalExcluded 2 w1159U :=
  intervalExcluded_join _ _ _ _ w1158Complete w1159Window (by decide +kernel)
theorem gap_at_least_three_w1159 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1159U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1159Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1159PrimeQ
#print axioms w1159Window
#print axioms gap_at_least_three_w1159
end Erdos287
