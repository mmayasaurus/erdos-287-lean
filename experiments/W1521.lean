module
public import W1520
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1521P : Nat := 6717973831
def w1521H : Nat := w1521P^359
def w1521N : Nat := 6*w1521H
def w1521Q : Nat := w1521N+1
def w1521U : Nat := 13590*(w1521N/5000)
private theorem w1521BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1521BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1521BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1521BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1521BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1521BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w1521BasePrime2063 : Nat.Prime 2063 := by norm_num
private theorem w1521BasePrime6717973831 : Nat.Prime 6717973831 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(19,1),(29,1),(197,1),(2063,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1521BasePrime2 | exact w1521BasePrime3 | exact w1521BasePrime5 | exact w1521BasePrime19 | exact w1521BasePrime29 | exact w1521BasePrime197 | exact w1521BasePrime2063
  · decide +kernel
theorem w1521PrimeP : w1521P.Prime := w1521BasePrime6717973831
theorem w1521PrimeQ : w1521Q.Prime :=
  prime_power_pocklington_fast w1521P 359 w1521Q 2 w1521PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1521Window : intervalExcluded (w1521N+1) w1521U :=
  prime_power_adjacent_window w1521P 358 w1521Q w1521N w1521U 16 2
    w1521PrimeP w1521PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1521Complete : intervalExcluded 2 w1521U :=
  intervalExcluded_join _ _ _ _ w1520Complete w1521Window (by decide +kernel)
theorem gap_at_least_three_w1521 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1521U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1521Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1521PrimeQ
#print axioms w1521Window
#print axioms gap_at_least_three_w1521
end Erdos287
