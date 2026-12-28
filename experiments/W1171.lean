module
public import W1170
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1171P : Nat := 19249093
def w1171H : Nat := w1171P^476
def w1171N : Nat := 6*w1171H
def w1171Q : Nat := w1171N+1
def w1171U : Nat := 13590*(w1171N/5000)
private theorem w1171BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1171BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1171BasePrime534697 : Nat.Prime 534697 := by norm_num
private theorem w1171BasePrime19249093 : Nat.Prime 19249093 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(534697,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1171BasePrime2 | exact w1171BasePrime3 | exact w1171BasePrime534697
  · decide +kernel
theorem w1171PrimeP : w1171P.Prime := w1171BasePrime19249093
theorem w1171PrimeQ : w1171Q.Prime :=
  prime_power_pocklington_fast w1171P 476 w1171Q 2 w1171PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1171Window : intervalExcluded (w1171N+1) w1171U :=
  prime_power_adjacent_window w1171P 475 w1171Q w1171N w1171U 16 2
    w1171PrimeP w1171PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1171Complete : intervalExcluded 2 w1171U :=
  intervalExcluded_join _ _ _ _ w1170Complete w1171Window (by decide +kernel)
theorem gap_at_least_three_w1171 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1171U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1171Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1171PrimeQ
#print axioms w1171Window
#print axioms gap_at_least_three_w1171
end Erdos287
