module
public import W282
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w283P : Nat := 2244653819
def w283H : Nat := w283P^353
def w283N : Nat := 8*w283H
def w283Q : Nat := w283N+1
def w283U : Nat := 13590*(w283N/5000)
private theorem w283BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w283BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w283BasePrime353 : Nat.Prime 353 := by norm_num
private theorem w283BasePrime6569 : Nat.Prime 6569 := by norm_num
private theorem w283BasePrime9275429 : Nat.Prime 9275429 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(353,1),(6569,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w283BasePrime2 | exact w283BasePrime353 | exact w283BasePrime6569
  · decide +kernel
private theorem w283BasePrime2244653819 : Nat.Prime 2244653819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,2),(9275429,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w283BasePrime2 | exact w283BasePrime11 | exact w283BasePrime9275429
  · decide +kernel
theorem w283PrimeP : w283P.Prime := w283BasePrime2244653819
theorem w283PrimeQ : w283Q.Prime :=
  prime_power_pocklington_fast w283P 353 w283Q 2 w283PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w283Window : intervalExcluded (w283N+1) w283U :=
  prime_power_adjacent_window w283P 352 w283Q w283N w283U 21 2
    w283PrimeP w283PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w283Complete : intervalExcluded 2 w283U :=
  intervalExcluded_join _ _ _ _ w282Complete w283Window (by decide +kernel)
theorem gap_at_least_three_w283 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w283U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w283Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w283PrimeQ
#print axioms w283Window
#print axioms gap_at_least_three_w283
end Erdos287
