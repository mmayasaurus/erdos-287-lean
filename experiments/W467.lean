module
public import W466
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w467P : Nat := 1806471743701
def w467H : Nat := w467P^272
def w467N : Nat := 10*w467H
def w467Q : Nat := w467N+1
def w467U : Nat := 13590*(w467N/5000)
private theorem w467BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w467BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w467BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w467BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w467BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w467BasePrime379 : Nat.Prime 379 := by norm_num
private theorem w467BasePrime4157 : Nat.Prime 4157 := by norm_num
private theorem w467BasePrime463197883 : Nat.Prime 463197883 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(7,2),(379,1),(4157,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w467BasePrime2 | exact w467BasePrime3 | exact w467BasePrime7 | exact w467BasePrime379 | exact w467BasePrime4157
  · decide +kernel
private theorem w467BasePrime1806471743701 : Nat.Prime 1806471743701 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,2),(13,1),(463197883,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w467BasePrime2 | exact w467BasePrime3 | exact w467BasePrime5 | exact w467BasePrime13 | exact w467BasePrime463197883
  · decide +kernel
theorem w467PrimeP : w467P.Prime := w467BasePrime1806471743701
theorem w467PrimeQ : w467Q.Prime :=
  prime_power_pocklington_fast w467P 272 w467Q 2 w467PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w467Window : intervalExcluded (w467N+1) w467U :=
  prime_power_adjacent_window w467P 271 w467Q w467N w467U 27 2
    w467PrimeP w467PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w467Complete : intervalExcluded 2 w467U :=
  intervalExcluded_join _ _ _ _ w466Complete w467Window (by decide +kernel)
theorem gap_at_least_three_w467 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w467U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w467Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w467PrimeQ
#print axioms w467Window
#print axioms gap_at_least_three_w467
end Erdos287
