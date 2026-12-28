module
public import W1116
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1117P : Nat := 11957533447
def w1117H : Nat := w1117P^343
def w1117N : Nat := 6*w1117H
def w1117Q : Nat := w1117N+1
def w1117U : Nat := 13590*(w1117N/5000)
private theorem w1117BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1117BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1117BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1117BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1117BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1117BasePrime1621 : Nat.Prime 1621 := by norm_num
private theorem w1117BasePrime1992922241 : Nat.Prime 1992922241 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,7),(5,1),(17,1),(113,1),(1621,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1117BasePrime2 | exact w1117BasePrime5 | exact w1117BasePrime17 | exact w1117BasePrime113 | exact w1117BasePrime1621
  · decide +kernel
private theorem w1117BasePrime11957533447 : Nat.Prime 11957533447 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(1992922241,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1117BasePrime2 | exact w1117BasePrime3 | exact w1117BasePrime1992922241
  · decide +kernel
theorem w1117PrimeP : w1117P.Prime := w1117BasePrime11957533447
theorem w1117PrimeQ : w1117Q.Prime :=
  prime_power_pocklington_fast w1117P 343 w1117Q 2 w1117PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1117Window : intervalExcluded (w1117N+1) w1117U :=
  prime_power_adjacent_window w1117P 342 w1117Q w1117N w1117U 16 2
    w1117PrimeP w1117PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1117Complete : intervalExcluded 2 w1117U :=
  intervalExcluded_join _ _ _ _ w1116Complete w1117Window (by decide +kernel)
theorem gap_at_least_three_w1117 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1117U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1117Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1117PrimeQ
#print axioms w1117Window
#print axioms gap_at_least_three_w1117
end Erdos287
