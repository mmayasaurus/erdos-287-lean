module
public import W1635
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1636P : Nat := 6441761323
def w1636H : Nat := w1636P^362
def w1636N : Nat := 4*w1636H
def w1636Q : Nat := w1636N+1
def w1636U : Nat := 13590*(w1636N/5000)
private theorem w1636BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1636BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1636BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1636BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1636BasePrime16633 : Nat.Prime 16633 := by norm_num
private theorem w1636BasePrime357875629 : Nat.Prime 357875629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(163,1),(16633,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1636BasePrime2 | exact w1636BasePrime3 | exact w1636BasePrime11 | exact w1636BasePrime163 | exact w1636BasePrime16633
  · decide +kernel
private theorem w1636BasePrime6441761323 : Nat.Prime 6441761323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(357875629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1636BasePrime2 | exact w1636BasePrime3 | exact w1636BasePrime357875629
  · decide +kernel
theorem w1636PrimeP : w1636P.Prime := w1636BasePrime6441761323
theorem w1636PrimeQ : w1636Q.Prime :=
  prime_power_pocklington_fast w1636P 362 w1636Q 2 w1636PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1636Window : intervalExcluded (w1636N+1) w1636U :=
  prime_power_adjacent_window w1636P 361 w1636Q w1636N w1636U 10 2
    w1636PrimeP w1636PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1636Complete : intervalExcluded 2 w1636U :=
  intervalExcluded_join _ _ _ _ w1635Complete w1636Window (by decide +kernel)
theorem gap_at_least_three_w1636 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1636U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1636Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1636PrimeQ
#print axioms w1636Window
#print axioms gap_at_least_three_w1636
end Erdos287
