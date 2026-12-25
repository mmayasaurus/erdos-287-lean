module
public import W392
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w393P : Nat := 807844837
def w393H : Nat := w393P^373
def w393N : Nat := 4*w393H
def w393Q : Nat := w393N+1
def w393U : Nat := 13590*(w393N/5000)
private theorem w393BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w393BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w393BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w393BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w393BasePrime18131 : Nat.Prime 18131 := by norm_num
private theorem w393BasePrime807844837 : Nat.Prime 807844837 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(47,1),(79,1),(18131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w393BasePrime2 | exact w393BasePrime3 | exact w393BasePrime47 | exact w393BasePrime79 | exact w393BasePrime18131
  · decide +kernel
theorem w393PrimeP : w393P.Prime := w393BasePrime807844837
theorem w393PrimeQ : w393Q.Prime :=
  prime_power_pocklington_fast w393P 373 w393Q 2 w393PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w393Window : intervalExcluded (w393N+1) w393U :=
  prime_power_adjacent_window w393P 372 w393Q w393N w393U 10 2
    w393PrimeP w393PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w393Complete : intervalExcluded 2 w393U :=
  intervalExcluded_join _ _ _ _ w392Complete w393Window (by decide +kernel)
theorem gap_at_least_three_w393 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w393U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w393Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w393PrimeQ
#print axioms w393Window
#print axioms gap_at_least_three_w393
end Erdos287
