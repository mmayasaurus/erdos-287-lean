module
public import W258
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w259P : Nat := 651075727
def w259H : Nat := w259P^374
def w259N : Nat := 4*w259H
def w259Q : Nat := w259N+1
def w259U : Nat := 13590*(w259N/5000)
private theorem w259BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w259BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w259BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w259BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w259BasePrime77509 : Nat.Prime 77509 := by norm_num
private theorem w259BasePrime7750901 : Nat.Prime 7750901 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(77509,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w259BasePrime2 | exact w259BasePrime5 | exact w259BasePrime77509
  · decide +kernel
private theorem w259BasePrime15501803 : Nat.Prime 15501803 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7750901,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w259BasePrime2 | exact w259BasePrime7750901
  · decide +kernel
private theorem w259BasePrime651075727 : Nat.Prime 651075727 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(7,1),(15501803,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w259BasePrime2 | exact w259BasePrime3 | exact w259BasePrime7 | exact w259BasePrime15501803
  · decide +kernel
theorem w259PrimeP : w259P.Prime := w259BasePrime651075727
theorem w259PrimeQ : w259Q.Prime :=
  prime_power_pocklington_fast w259P 374 w259Q 2 w259PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w259Window : intervalExcluded (w259N+1) w259U :=
  prime_power_adjacent_window w259P 373 w259Q w259N w259U 10 2
    w259PrimeP w259PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w259Complete : intervalExcluded 2 w259U :=
  intervalExcluded_join _ _ _ _ w258Complete w259Window (by decide +kernel)
theorem gap_at_least_three_w259 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w259U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w259Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w259PrimeQ
#print axioms w259Window
#print axioms gap_at_least_three_w259
end Erdos287
