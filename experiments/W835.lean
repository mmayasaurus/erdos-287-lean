module
public import W834
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w835P : Nat := 142265858551
def w835H : Nat := w835P^305
def w835N : Nat := 6*w835H
def w835Q : Nat := w835N+1
def w835U : Nat := 13590*(w835N/5000)
private theorem w835BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w835BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w835BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w835BasePrime523 : Nat.Prime 523 := by norm_num
private theorem w835BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w835BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w835BasePrime773 : Nat.Prime 773 := by norm_num
private theorem w835BasePrime1813459 : Nat.Prime 1813459 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(17,1),(23,1),(773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w835BasePrime2 | exact w835BasePrime3 | exact w835BasePrime17 | exact w835BasePrime23 | exact w835BasePrime773
  · decide +kernel
private theorem w835BasePrime142265858551 : Nat.Prime 142265858551 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(5,2),(523,1),(1813459,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w835BasePrime2 | exact w835BasePrime3 | exact w835BasePrime5 | exact w835BasePrime523 | exact w835BasePrime1813459
  · decide +kernel
theorem w835PrimeP : w835P.Prime := w835BasePrime142265858551
theorem w835PrimeQ : w835Q.Prime :=
  prime_power_pocklington_fast w835P 305 w835Q 2 w835PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w835Window : intervalExcluded (w835N+1) w835U :=
  prime_power_adjacent_window w835P 304 w835Q w835N w835U 16 2
    w835PrimeP w835PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w835Complete : intervalExcluded 2 w835U :=
  intervalExcluded_join _ _ _ _ w834Complete w835Window (by decide +kernel)
theorem gap_at_least_three_w835 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w835U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w835Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w835PrimeQ
#print axioms w835Window
#print axioms gap_at_least_three_w835
end Erdos287
