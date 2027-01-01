module
public import W1529
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1530P : Nat := 17069517713
def w1530H : Nat := w1530P^345
def w1530N : Nat := 2*w1530H
def w1530Q : Nat := w1530N+1
def w1530U : Nat := 13590*(w1530N/5000)
private theorem w1530BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1530BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1530BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1530BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1530BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1530BasePrime12743 : Nat.Prime 12743 := by norm_num
private theorem w1530BasePrime1784021 : Nat.Prime 1784021 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(7,1),(12743,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1530BasePrime2 | exact w1530BasePrime5 | exact w1530BasePrime7 | exact w1530BasePrime12743
  · decide +kernel
private theorem w1530BasePrime3568043 : Nat.Prime 3568043 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1784021,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1530BasePrime2 | exact w1530BasePrime1784021
  · decide +kernel
private theorem w1530BasePrime17069517713 : Nat.Prime 17069517713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(13,1),(23,1),(3568043,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1530BasePrime2 | exact w1530BasePrime13 | exact w1530BasePrime23 | exact w1530BasePrime3568043
  · decide +kernel
theorem w1530PrimeP : w1530P.Prime := w1530BasePrime17069517713
theorem w1530PrimeQ : w1530Q.Prime :=
  prime_power_pocklington_fast w1530P 345 w1530Q 2 w1530PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1530Window : intervalExcluded (w1530N+1) w1530U :=
  prime_power_adjacent_window w1530P 344 w1530Q w1530N w1530U 5 2
    w1530PrimeP w1530PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1530Complete : intervalExcluded 2 w1530U :=
  intervalExcluded_join _ _ _ _ w1529Complete w1530Window (by decide +kernel)
theorem gap_at_least_three_w1530 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1530U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1530Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1530PrimeQ
#print axioms w1530Window
#print axioms gap_at_least_three_w1530
end Erdos287
