module
public import W1750
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1751P : Nat := 44785729
def w1751H : Nat := w1751P^467
def w1751N : Nat := 4*w1751H
def w1751Q : Nat := w1751N+1
def w1751U : Nat := 13590*(w1751N/5000)
private theorem w1751BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1751BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1751BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1751BasePrime5981 : Nat.Prime 5981 := by norm_num
private theorem w1751BasePrime44785729 : Nat.Prime 44785729 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,6),(3,2),(13,1),(5981,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1751BasePrime2 | exact w1751BasePrime3 | exact w1751BasePrime13 | exact w1751BasePrime5981
  · decide +kernel
theorem w1751PrimeP : w1751P.Prime := w1751BasePrime44785729
theorem w1751PrimeQ : w1751Q.Prime :=
  prime_power_pocklington_fast w1751P 467 w1751Q 2 w1751PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1751Window : intervalExcluded (w1751N+1) w1751U :=
  prime_power_adjacent_window w1751P 466 w1751Q w1751N w1751U 10 2
    w1751PrimeP w1751PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1751Complete : intervalExcluded 2 w1751U :=
  intervalExcluded_join _ _ _ _ w1750Complete w1751Window (by decide +kernel)
theorem gap_at_least_three_w1751 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1751U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1751Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1751PrimeQ
#print axioms w1751Window
#print axioms gap_at_least_three_w1751
end Erdos287
