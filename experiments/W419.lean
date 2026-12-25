module
public import W418
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w419P : Nat := 1553973583
def w419H : Nat := w419P^362
def w419N : Nat := 4*w419H
def w419Q : Nat := w419N+1
def w419U : Nat := 13590*(w419N/5000)
private theorem w419BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w419BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w419BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w419BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w419BasePrime999983 : Nat.Prime 999983 := by norm_num
private theorem w419BasePrime1553973583 : Nat.Prime 1553973583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(37,1),(999983,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w419BasePrime2 | exact w419BasePrime3 | exact w419BasePrime7 | exact w419BasePrime37 | exact w419BasePrime999983
  · decide +kernel
theorem w419PrimeP : w419P.Prime := w419BasePrime1553973583
theorem w419PrimeQ : w419Q.Prime :=
  prime_power_pocklington_fast w419P 362 w419Q 2 w419PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w419Window : intervalExcluded (w419N+1) w419U :=
  prime_power_adjacent_window w419P 361 w419Q w419N w419U 10 2
    w419PrimeP w419PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w419Complete : intervalExcluded 2 w419U :=
  intervalExcluded_join _ _ _ _ w418Complete w419Window (by decide +kernel)
theorem gap_at_least_three_w419 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w419U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w419Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w419PrimeQ
#print axioms w419Window
#print axioms gap_at_least_three_w419
end Erdos287
