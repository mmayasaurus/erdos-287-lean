module
public import W1280
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1281P : Nat := 67961302666903
def w1281H : Nat := w1281P^252
def w1281N : Nat := 10*w1281H
def w1281Q : Nat := w1281N+1
def w1281U : Nat := 13590*(w1281N/5000)
private theorem w1281BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1281BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1281BasePrime179 : Nat.Prime 179 := by norm_num
private theorem w1281BasePrime11149 : Nat.Prime 11149 := by norm_num
private theorem w1281BasePrime52553 : Nat.Prime 52553 := by norm_num
private theorem w1281BasePrime1891909 : Nat.Prime 1891909 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(52553,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1281BasePrime2 | exact w1281BasePrime3 | exact w1281BasePrime52553
  · decide +kernel
private theorem w1281BasePrime67961302666903 : Nat.Prime 67961302666903 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(179,1),(11149,1),(1891909,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1281BasePrime2 | exact w1281BasePrime3 | exact w1281BasePrime179 | exact w1281BasePrime11149 | exact w1281BasePrime1891909
  · decide +kernel
theorem w1281PrimeP : w1281P.Prime := w1281BasePrime67961302666903
theorem w1281PrimeQ : w1281Q.Prime :=
  prime_power_pocklington_fast w1281P 252 w1281Q 2 w1281PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1281Window : intervalExcluded (w1281N+1) w1281U :=
  prime_power_adjacent_window w1281P 251 w1281Q w1281N w1281U 27 2
    w1281PrimeP w1281PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1281Complete : intervalExcluded 2 w1281U :=
  intervalExcluded_join _ _ _ _ w1280Complete w1281Window (by decide +kernel)
theorem gap_at_least_three_w1281 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1281U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1281Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1281PrimeQ
#print axioms w1281Window
#print axioms gap_at_least_three_w1281
end Erdos287
