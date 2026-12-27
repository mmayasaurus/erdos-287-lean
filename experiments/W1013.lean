module
public import W1012
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1013P : Nat := 33178633
def w1013H : Nat := w1013P^457
def w1013N : Nat := 6*w1013H
def w1013Q : Nat := w1013N+1
def w1013U : Nat := 13590*(w1013N/5000)
private theorem w1013BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1013BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1013BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1013BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w1013BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w1013BasePrime33178633 : Nat.Prime 33178633 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(61,1),(131,1),(173,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1013BasePrime2 | exact w1013BasePrime3 | exact w1013BasePrime61 | exact w1013BasePrime131 | exact w1013BasePrime173
  · decide +kernel
theorem w1013PrimeP : w1013P.Prime := w1013BasePrime33178633
theorem w1013PrimeQ : w1013Q.Prime :=
  prime_power_pocklington_fast w1013P 457 w1013Q 2 w1013PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1013Window : intervalExcluded (w1013N+1) w1013U :=
  prime_power_adjacent_window w1013P 456 w1013Q w1013N w1013U 16 2
    w1013PrimeP w1013PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1013Complete : intervalExcluded 2 w1013U :=
  intervalExcluded_join _ _ _ _ w1012Complete w1013Window (by decide +kernel)
theorem gap_at_least_three_w1013 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1013U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1013Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1013PrimeQ
#print axioms w1013Window
#print axioms gap_at_least_three_w1013
end Erdos287
