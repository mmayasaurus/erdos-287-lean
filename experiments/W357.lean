module
public import W356
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w357P : Nat := 74547476039
def w357H : Nat := w357P^305
def w357N : Nat := 2*w357H
def w357Q : Nat := w357N+1
def w357U : Nat := 13590*(w357N/5000)
private theorem w357BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w357BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w357BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w357BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w357BasePrime624539 : Nat.Prime 624539 := by norm_num
private theorem w357BasePrime26230639 : Nat.Prime 26230639 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(624539,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w357BasePrime2 | exact w357BasePrime3 | exact w357BasePrime7 | exact w357BasePrime624539
  · decide +kernel
private theorem w357BasePrime74547476039 : Nat.Prime 74547476039 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,2),(29,1),(26230639,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w357BasePrime2 | exact w357BasePrime7 | exact w357BasePrime29 | exact w357BasePrime26230639
  · decide +kernel
theorem w357PrimeP : w357P.Prime := w357BasePrime74547476039
theorem w357PrimeQ : w357Q.Prime :=
  prime_power_pocklington_fast w357P 305 w357Q 2 w357PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w357Window : intervalExcluded (w357N+1) w357U :=
  prime_power_adjacent_window w357P 304 w357Q w357N w357U 5 2
    w357PrimeP w357PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w357Complete : intervalExcluded 2 w357U :=
  intervalExcluded_join _ _ _ _ w356Complete w357Window (by decide +kernel)
theorem gap_at_least_three_w357 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w357U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w357Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w357PrimeQ
#print axioms w357Window
#print axioms gap_at_least_three_w357
end Erdos287
