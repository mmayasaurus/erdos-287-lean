module
public import W680
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w681P : Nat := 16757837
def w681H : Nat := w681P^467
def w681N : Nat := 6*w681H
def w681Q : Nat := w681N+1
def w681U : Nat := 13590*(w681N/5000)
private theorem w681BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w681BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w681BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w681BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w681BasePrime7673 : Nat.Prime 7673 := by norm_num
private theorem w681BasePrime4189459 : Nat.Prime 4189459 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(13,1),(7673,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w681BasePrime2 | exact w681BasePrime3 | exact w681BasePrime7 | exact w681BasePrime13 | exact w681BasePrime7673
  · decide +kernel
private theorem w681BasePrime16757837 : Nat.Prime 16757837 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(4189459,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w681BasePrime2 | exact w681BasePrime4189459
  · decide +kernel
theorem w681PrimeP : w681P.Prime := w681BasePrime16757837
theorem w681PrimeQ : w681Q.Prime :=
  prime_power_pocklington_fast w681P 467 w681Q 2 w681PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w681Window : intervalExcluded (w681N+1) w681U :=
  prime_power_adjacent_window w681P 466 w681Q w681N w681U 16 2
    w681PrimeP w681PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w681Complete : intervalExcluded 2 w681U :=
  intervalExcluded_join _ _ _ _ w680Complete w681Window (by decide +kernel)
theorem gap_at_least_three_w681 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w681U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w681Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w681PrimeQ
#print axioms w681Window
#print axioms gap_at_least_three_w681
end Erdos287
