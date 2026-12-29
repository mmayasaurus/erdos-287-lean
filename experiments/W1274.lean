module
public import W1273
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1274P : Nat := 20443502567
def w1274H : Nat := w1274P^338
def w1274N : Nat := 4*w1274H
def w1274Q : Nat := w1274N+1
def w1274U : Nat := 13590*(w1274N/5000)
private theorem w1274BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1274BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1274BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1274BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1274BasePrime20627 : Nat.Prime 20627 := by norm_num
private theorem w1274BasePrime57425569 : Nat.Prime 57425569 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,5),(3,1),(29,1),(20627,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1274BasePrime2 | exact w1274BasePrime3 | exact w1274BasePrime29 | exact w1274BasePrime20627
  · decide +kernel
private theorem w1274BasePrime10221751283 : Nat.Prime 10221751283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(89,1),(57425569,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1274BasePrime2 | exact w1274BasePrime89 | exact w1274BasePrime57425569
  · decide +kernel
private theorem w1274BasePrime20443502567 : Nat.Prime 20443502567 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(10221751283,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1274BasePrime2 | exact w1274BasePrime10221751283
  · decide +kernel
theorem w1274PrimeP : w1274P.Prime := w1274BasePrime20443502567
theorem w1274PrimeQ : w1274Q.Prime :=
  prime_power_pocklington_fast w1274P 338 w1274Q 2 w1274PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1274Window : intervalExcluded (w1274N+1) w1274U :=
  prime_power_adjacent_window w1274P 337 w1274Q w1274N w1274U 10 2
    w1274PrimeP w1274PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1274Complete : intervalExcluded 2 w1274U :=
  intervalExcluded_join _ _ _ _ w1273Complete w1274Window (by decide +kernel)
theorem gap_at_least_three_w1274 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1274U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1274Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1274PrimeQ
#print axioms w1274Window
#print axioms gap_at_least_three_w1274
end Erdos287
