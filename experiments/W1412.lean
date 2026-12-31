module
public import W1411
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1412P : Nat := 1410041046857
def w1412H : Nat := w1412P^289
def w1412N : Nat := 6*w1412H
def w1412Q : Nat := w1412N+1
def w1412U : Nat := 13590*(w1412N/5000)
private theorem w1412BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1412BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1412BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1412BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1412BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1412BasePrime923953 : Nat.Prime 923953 := by norm_num
private theorem w1412BasePrime20326967 : Nat.Prime 20326967 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(11,1),(923953,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1412BasePrime2 | exact w1412BasePrime11 | exact w1412BasePrime923953
  · decide +kernel
private theorem w1412BasePrime1410041046857 : Nat.Prime 1410041046857 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(23,1),(29,1),(20326967,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1412BasePrime2 | exact w1412BasePrime13 | exact w1412BasePrime23 | exact w1412BasePrime29 | exact w1412BasePrime20326967
  · decide +kernel
theorem w1412PrimeP : w1412P.Prime := w1412BasePrime1410041046857
theorem w1412PrimeQ : w1412Q.Prime :=
  prime_power_pocklington_fast w1412P 289 w1412Q 2 w1412PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1412Window : intervalExcluded (w1412N+1) w1412U :=
  prime_power_adjacent_window w1412P 288 w1412Q w1412N w1412U 16 2
    w1412PrimeP w1412PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1412Complete : intervalExcluded 2 w1412U :=
  intervalExcluded_join _ _ _ _ w1411Complete w1412Window (by decide +kernel)
theorem gap_at_least_three_w1412 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1412U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1412Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1412PrimeQ
#print axioms w1412Window
#print axioms gap_at_least_three_w1412
end Erdos287
