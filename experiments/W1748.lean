module
public import W1747
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1748P : Nat := 1368885971
def w1748H : Nat := w1748P^391
def w1748N : Nat := 8*w1748H
def w1748Q : Nat := w1748N+1
def w1748U : Nat := 13590*(w1748N/5000)
private theorem w1748BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1748BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1748BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1748BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w1748BasePrime47713 : Nat.Prime 47713 := by norm_num
private theorem w1748BasePrime1368885971 : Nat.Prime 1368885971 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(19,1),(151,1),(47713,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1748BasePrime2 | exact w1748BasePrime5 | exact w1748BasePrime19 | exact w1748BasePrime151 | exact w1748BasePrime47713
  · decide +kernel
theorem w1748PrimeP : w1748P.Prime := w1748BasePrime1368885971
theorem w1748PrimeQ : w1748Q.Prime :=
  prime_power_pocklington_fast w1748P 391 w1748Q 2 w1748PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1748Window : intervalExcluded (w1748N+1) w1748U :=
  prime_power_adjacent_window w1748P 390 w1748Q w1748N w1748U 21 2
    w1748PrimeP w1748PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1748Complete : intervalExcluded 2 w1748U :=
  intervalExcluded_join _ _ _ _ w1747Complete w1748Window (by decide +kernel)
theorem gap_at_least_three_w1748 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1748U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1748Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1748PrimeQ
#print axioms w1748Window
#print axioms gap_at_least_three_w1748
end Erdos287
