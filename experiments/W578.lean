module
public import W577
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w578P : Nat := 4962163
def w578H : Nat := w578P^501
def w578N : Nat := 6*w578H
def w578Q : Nat := w578N+1
def w578U : Nat := 13590*(w578N/5000)
private theorem w578BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w578BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w578BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w578BasePrime5477 : Nat.Prime 5477 := by norm_num
private theorem w578BasePrime4962163 : Nat.Prime 4962163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(151,1),(5477,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w578BasePrime2 | exact w578BasePrime3 | exact w578BasePrime151 | exact w578BasePrime5477
  · decide +kernel
theorem w578PrimeP : w578P.Prime := w578BasePrime4962163
theorem w578PrimeQ : w578Q.Prime :=
  prime_power_pocklington_fast w578P 501 w578Q 2 w578PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w578Window : intervalExcluded (w578N+1) w578U :=
  prime_power_adjacent_window w578P 500 w578Q w578N w578U 16 2
    w578PrimeP w578PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w578Complete : intervalExcluded 2 w578U :=
  intervalExcluded_join _ _ _ _ w577Complete w578Window (by decide +kernel)
theorem gap_at_least_three_w578 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w578U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w578Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w578PrimeQ
#print axioms w578Window
#print axioms gap_at_least_three_w578
end Erdos287
