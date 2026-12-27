module
public import W1052
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1053P : Nat := 196141177993
def w1053H : Nat := w1053P^305
def w1053N : Nat := 6*w1053H
def w1053Q : Nat := w1053N+1
def w1053U : Nat := 13590*(w1053N/5000)
private theorem w1053BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1053BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1053BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1053BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1053BasePrime1663 : Nat.Prime 1663 := by norm_num
private theorem w1053BasePrime4969 : Nat.Prime 4969 := by norm_num
private theorem w1053BasePrime196141177993 : Nat.Prime 196141177993 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(23,1),(43,1),(1663,1),(4969,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1053BasePrime2 | exact w1053BasePrime3 | exact w1053BasePrime23 | exact w1053BasePrime43 | exact w1053BasePrime1663 | exact w1053BasePrime4969
  · decide +kernel
theorem w1053PrimeP : w1053P.Prime := w1053BasePrime196141177993
theorem w1053PrimeQ : w1053Q.Prime :=
  prime_power_pocklington_fast w1053P 305 w1053Q 2 w1053PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1053Window : intervalExcluded (w1053N+1) w1053U :=
  prime_power_adjacent_window w1053P 304 w1053Q w1053N w1053U 16 2
    w1053PrimeP w1053PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1053Complete : intervalExcluded 2 w1053U :=
  intervalExcluded_join _ _ _ _ w1052Complete w1053Window (by decide +kernel)
theorem gap_at_least_three_w1053 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1053U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1053Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1053PrimeQ
#print axioms w1053Window
#print axioms gap_at_least_three_w1053
end Erdos287
