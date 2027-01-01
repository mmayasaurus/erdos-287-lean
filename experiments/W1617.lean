module
public import W1616
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1617P : Nat := 16663510861
def w1617H : Nat := w1617P^347
def w1617N : Nat := 6*w1617H
def w1617Q : Nat := w1617N+1
def w1617U : Nat := 13590*(w1617N/5000)
private theorem w1617BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1617BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1617BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1617BasePrime289297 : Nat.Prime 289297 := by norm_num
private theorem w1617BasePrime4628753 : Nat.Prime 4628753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(289297,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1617BasePrime2 | exact w1617BasePrime289297
  · decide +kernel
private theorem w1617BasePrime277725181 : Nat.Prime 277725181 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(4628753,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1617BasePrime2 | exact w1617BasePrime3 | exact w1617BasePrime5 | exact w1617BasePrime4628753
  · decide +kernel
private theorem w1617BasePrime16663510861 : Nat.Prime 16663510861 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,2),(3,1),(5,1),(277725181,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1617BasePrime2 | exact w1617BasePrime3 | exact w1617BasePrime5 | exact w1617BasePrime277725181
  · decide +kernel
theorem w1617PrimeP : w1617P.Prime := w1617BasePrime16663510861
theorem w1617PrimeQ : w1617Q.Prime :=
  prime_power_pocklington_fast w1617P 347 w1617Q 2 w1617PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1617Window : intervalExcluded (w1617N+1) w1617U :=
  prime_power_adjacent_window w1617P 346 w1617Q w1617N w1617U 16 2
    w1617PrimeP w1617PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1617Complete : intervalExcluded 2 w1617U :=
  intervalExcluded_join _ _ _ _ w1616Complete w1617Window (by decide +kernel)
theorem gap_at_least_three_w1617 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1617U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1617Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1617PrimeQ
#print axioms w1617Window
#print axioms gap_at_least_three_w1617
end Erdos287
