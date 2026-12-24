module
public import W227
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w228P : Nat := 183485839
def w228H : Nat := w228P^398
def w228N : Nat := 6*w228H
def w228Q : Nat := w228N+1
def w228U : Nat := 13590*(w228N/5000)
private theorem w228BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w228BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w228BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w228BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w228BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w228BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w228BasePrime183485839 : Nat.Prime 183485839 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(31,1),(47,1),(139,1),(151,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w228BasePrime2 | exact w228BasePrime3 | exact w228BasePrime31 | exact w228BasePrime47 | exact w228BasePrime139 | exact w228BasePrime151
  · decide +kernel
theorem w228PrimeP : w228P.Prime := w228BasePrime183485839
theorem w228PrimeQ : w228Q.Prime :=
  prime_power_pocklington_fast w228P 398 w228Q 2 w228PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w228Window : intervalExcluded (w228N+1) w228U :=
  prime_power_adjacent_window w228P 397 w228Q w228N w228U 16 2
    w228PrimeP w228PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w228Complete : intervalExcluded 2 w228U :=
  intervalExcluded_join _ _ _ _ w227Complete w228Window (by decide +kernel)
theorem gap_at_least_three_w228 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w228U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w228Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w228PrimeQ
#print axioms w228Window
#print axioms gap_at_least_three_w228
end Erdos287
