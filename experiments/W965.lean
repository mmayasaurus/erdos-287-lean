module
public import W964
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w965P : Nat := 5270497
def w965H : Nat := w965P^510
def w965N : Nat := 4*w965H
def w965Q : Nat := w965N+1
def w965U : Nat := 13590*(w965N/5000)
private theorem w965BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w965BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w965BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w965BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w965BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w965BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w965BasePrime5270497 : Nat.Prime 5270497 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(7,1),(11,1),(23,1),(31,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w965BasePrime2 | exact w965BasePrime3 | exact w965BasePrime7 | exact w965BasePrime11 | exact w965BasePrime23 | exact w965BasePrime31
  · decide +kernel
theorem w965PrimeP : w965P.Prime := w965BasePrime5270497
theorem w965PrimeQ : w965Q.Prime :=
  prime_power_pocklington_fast w965P 510 w965Q 2 w965PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w965Window : intervalExcluded (w965N+1) w965U :=
  prime_power_adjacent_window w965P 509 w965Q w965N w965U 10 2
    w965PrimeP w965PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w965Complete : intervalExcluded 2 w965U :=
  intervalExcluded_join _ _ _ _ w964Complete w965Window (by decide +kernel)
theorem gap_at_least_three_w965 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w965U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w965Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w965PrimeQ
#print axioms w965Window
#print axioms gap_at_least_three_w965
end Erdos287
