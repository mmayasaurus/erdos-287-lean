module
public import W529
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w530P : Nat := 137607797
def w530H : Nat := w530P^411
def w530N : Nat := 6*w530H
def w530Q : Nat := w530N+1
def w530U : Nat := 13590*(w530N/5000)
private theorem w530BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w530BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w530BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w530BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w530BasePrime24091 : Nat.Prime 24091 := by norm_num
private theorem w530BasePrime34401949 : Nat.Prime 34401949 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(17,1),(24091,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w530BasePrime2 | exact w530BasePrime3 | exact w530BasePrime7 | exact w530BasePrime17 | exact w530BasePrime24091
  · decide +kernel
private theorem w530BasePrime137607797 : Nat.Prime 137607797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(34401949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w530BasePrime2 | exact w530BasePrime34401949
  · decide +kernel
theorem w530PrimeP : w530P.Prime := w530BasePrime137607797
theorem w530PrimeQ : w530Q.Prime :=
  prime_power_pocklington_fast w530P 411 w530Q 2 w530PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w530Window : intervalExcluded (w530N+1) w530U :=
  prime_power_adjacent_window w530P 410 w530Q w530N w530U 16 2
    w530PrimeP w530PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w530Complete : intervalExcluded 2 w530U :=
  intervalExcluded_join _ _ _ _ w529Complete w530Window (by decide +kernel)
theorem gap_at_least_three_w530 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w530U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w530Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w530PrimeQ
#print axioms w530Window
#print axioms gap_at_least_three_w530
end Erdos287
