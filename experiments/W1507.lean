module
public import W1506
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1507P : Nat := 17266661
def w1507H : Nat := w1507P^487
def w1507N : Nat := 6*w1507H
def w1507Q : Nat := w1507N+1
def w1507U : Nat := 13590*(w1507N/5000)
private theorem w1507BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1507BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1507BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1507BasePrime14153 : Nat.Prime 14153 := by norm_num
private theorem w1507BasePrime17266661 : Nat.Prime 17266661 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(61,1),(14153,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1507BasePrime2 | exact w1507BasePrime5 | exact w1507BasePrime61 | exact w1507BasePrime14153
  · decide +kernel
theorem w1507PrimeP : w1507P.Prime := w1507BasePrime17266661
theorem w1507PrimeQ : w1507Q.Prime :=
  prime_power_pocklington_fast w1507P 487 w1507Q 2 w1507PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1507Window : intervalExcluded (w1507N+1) w1507U :=
  prime_power_adjacent_window w1507P 486 w1507Q w1507N w1507U 16 2
    w1507PrimeP w1507PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1507Complete : intervalExcluded 2 w1507U :=
  intervalExcluded_join _ _ _ _ w1506Complete w1507Window (by decide +kernel)
theorem gap_at_least_three_w1507 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1507U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1507Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1507PrimeQ
#print axioms w1507Window
#print axioms gap_at_least_three_w1507
end Erdos287
