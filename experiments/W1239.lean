module
public import W1238
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1239P : Nat := 108506141
def w1239H : Nat := w1239P^433
def w1239N : Nat := 6*w1239H
def w1239Q : Nat := w1239N+1
def w1239U : Nat := 13590*(w1239N/5000)
private theorem w1239BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1239BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1239BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1239BasePrime55931 : Nat.Prime 55931 := by norm_num
private theorem w1239BasePrime108506141 : Nat.Prime 108506141 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(97,1),(55931,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1239BasePrime2 | exact w1239BasePrime5 | exact w1239BasePrime97 | exact w1239BasePrime55931
  · decide +kernel
theorem w1239PrimeP : w1239P.Prime := w1239BasePrime108506141
theorem w1239PrimeQ : w1239Q.Prime :=
  prime_power_pocklington_fast w1239P 433 w1239Q 2 w1239PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1239Window : intervalExcluded (w1239N+1) w1239U :=
  prime_power_adjacent_window w1239P 432 w1239Q w1239N w1239U 16 2
    w1239PrimeP w1239PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1239Complete : intervalExcluded 2 w1239U :=
  intervalExcluded_join _ _ _ _ w1238Complete w1239Window (by decide +kernel)
theorem gap_at_least_three_w1239 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1239U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1239Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1239PrimeQ
#print axioms w1239Window
#print axioms gap_at_least_three_w1239
end Erdos287
