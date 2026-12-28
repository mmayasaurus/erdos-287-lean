module
public import W1152
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1153P : Nat := 2532161
def w1153H : Nat := w1153P^541
def w1153N : Nat := 6*w1153H
def w1153Q : Nat := w1153N+1
def w1153U : Nat := 13590*(w1153N/5000)
private theorem w1153BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1153BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1153BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1153BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w1153BasePrime2532161 : Nat.Prime 2532161 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,6),(5,1),(41,1),(193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1153BasePrime2 | exact w1153BasePrime5 | exact w1153BasePrime41 | exact w1153BasePrime193
  · decide +kernel
theorem w1153PrimeP : w1153P.Prime := w1153BasePrime2532161
theorem w1153PrimeQ : w1153Q.Prime :=
  prime_power_pocklington_fast w1153P 541 w1153Q 2 w1153PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1153Window : intervalExcluded (w1153N+1) w1153U :=
  prime_power_adjacent_window w1153P 540 w1153Q w1153N w1153U 16 2
    w1153PrimeP w1153PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1153Complete : intervalExcluded 2 w1153U :=
  intervalExcluded_join _ _ _ _ w1152Complete w1153Window (by decide +kernel)
theorem gap_at_least_three_w1153 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1153U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1153Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1153PrimeQ
#print axioms w1153Window
#print axioms gap_at_least_three_w1153
end Erdos287
