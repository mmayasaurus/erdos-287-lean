module
public import W1374
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1375P : Nat := 19246901
def w1375H : Nat := w1375P^481
def w1375N : Nat := 2*w1375H
def w1375Q : Nat := w1375N+1
def w1375U : Nat := 13590*(w1375N/5000)
private theorem w1375BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1375BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1375BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w1375BasePrime977 : Nat.Prime 977 := by norm_num
private theorem w1375BasePrime19246901 : Nat.Prime 19246901 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(197,1),(977,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1375BasePrime2 | exact w1375BasePrime5 | exact w1375BasePrime197 | exact w1375BasePrime977
  · decide +kernel
theorem w1375PrimeP : w1375P.Prime := w1375BasePrime19246901
theorem w1375PrimeQ : w1375Q.Prime :=
  prime_power_pocklington_fast w1375P 481 w1375Q 2 w1375PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1375Window : intervalExcluded (w1375N+1) w1375U :=
  prime_power_adjacent_window w1375P 480 w1375Q w1375N w1375U 5 2
    w1375PrimeP w1375PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1375Complete : intervalExcluded 2 w1375U :=
  intervalExcluded_join _ _ _ _ w1374Complete w1375Window (by decide +kernel)
theorem gap_at_least_three_w1375 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1375U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1375Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1375PrimeQ
#print axioms w1375Window
#print axioms gap_at_least_three_w1375
end Erdos287
