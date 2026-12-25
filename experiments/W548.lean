module
public import W547
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w548P : Nat := 102447739
def w548H : Nat := w548P^418
def w548N : Nat := 6*w548H
def w548Q : Nat := w548N+1
def w548U : Nat := 13590*(w548N/5000)
private theorem w548BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w548BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w548BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w548BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w548BasePrime3271 : Nat.Prime 3271 := by norm_num
private theorem w548BasePrime5691541 : Nat.Prime 5691541 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(29,1),(3271,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w548BasePrime2 | exact w548BasePrime3 | exact w548BasePrime5 | exact w548BasePrime29 | exact w548BasePrime3271
  · decide +kernel
private theorem w548BasePrime102447739 : Nat.Prime 102447739 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(5691541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w548BasePrime2 | exact w548BasePrime3 | exact w548BasePrime5691541
  · decide +kernel
theorem w548PrimeP : w548P.Prime := w548BasePrime102447739
theorem w548PrimeQ : w548Q.Prime :=
  prime_power_pocklington_fast w548P 418 w548Q 2 w548PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w548Window : intervalExcluded (w548N+1) w548U :=
  prime_power_adjacent_window w548P 417 w548Q w548N w548U 16 2
    w548PrimeP w548PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w548Complete : intervalExcluded 2 w548U :=
  intervalExcluded_join _ _ _ _ w547Complete w548Window (by decide +kernel)
theorem gap_at_least_three_w548 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w548U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w548Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w548PrimeQ
#print axioms w548Window
#print axioms gap_at_least_three_w548
end Erdos287
