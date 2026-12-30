module
public import W1340
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1341P : Nat := 96605529732421
def w1341H : Nat := w1341P^250
def w1341N : Nat := 6*w1341H
def w1341Q : Nat := w1341N+1
def w1341U : Nat := 13590*(w1341N/5000)
private theorem w1341BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1341BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1341BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1341BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1341BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1341BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1341BasePrime543509 : Nat.Prime 543509 := by norm_num
private theorem w1341BasePrime118484963 : Nat.Prime 118484963 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(109,1),(543509,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1341BasePrime2 | exact w1341BasePrime109 | exact w1341BasePrime543509
  · decide +kernel
private theorem w1341BasePrime96605529732421 : Nat.Prime 96605529732421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(3,1),(5,1),(107,1),(127,1),(118484963,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1341BasePrime2 | exact w1341BasePrime3 | exact w1341BasePrime5 | exact w1341BasePrime107 | exact w1341BasePrime127 | exact w1341BasePrime118484963
  · decide +kernel
theorem w1341PrimeP : w1341P.Prime := w1341BasePrime96605529732421
theorem w1341PrimeQ : w1341Q.Prime :=
  prime_power_pocklington_fast w1341P 250 w1341Q 2 w1341PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1341Window : intervalExcluded (w1341N+1) w1341U :=
  prime_power_adjacent_window w1341P 249 w1341Q w1341N w1341U 16 2
    w1341PrimeP w1341PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1341Complete : intervalExcluded 2 w1341U :=
  intervalExcluded_join _ _ _ _ w1340Complete w1341Window (by decide +kernel)
theorem gap_at_least_three_w1341 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1341U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1341Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1341PrimeQ
#print axioms w1341Window
#print axioms gap_at_least_three_w1341
end Erdos287
