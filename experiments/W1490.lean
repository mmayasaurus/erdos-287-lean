module
public import W1489
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1490P : Nat := 83248378644727
def w1490H : Nat := w1490P^253
def w1490N : Nat := 4*w1490H
def w1490Q : Nat := w1490N+1
def w1490U : Nat := 13590*(w1490N/5000)
private theorem w1490BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1490BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1490BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1490BasePrime523 : Nat.Prime 523 := by norm_num
private theorem w1490BasePrime1093 : Nat.Prime 1093 := by norm_num
private theorem w1490BasePrime14737 : Nat.Prime 14737 := by norm_num
private theorem w1490BasePrime83248378644727 : Nat.Prime 83248378644727 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,4),(61,1),(523,1),(1093,1),(14737,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1490BasePrime2 | exact w1490BasePrime3 | exact w1490BasePrime61 | exact w1490BasePrime523 | exact w1490BasePrime1093 | exact w1490BasePrime14737
  · decide +kernel
theorem w1490PrimeP : w1490P.Prime := w1490BasePrime83248378644727
theorem w1490PrimeQ : w1490Q.Prime :=
  prime_power_pocklington_fast w1490P 253 w1490Q 2 w1490PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1490Window : intervalExcluded (w1490N+1) w1490U :=
  prime_power_adjacent_window w1490P 252 w1490Q w1490N w1490U 10 2
    w1490PrimeP w1490PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1490Complete : intervalExcluded 2 w1490U :=
  intervalExcluded_join _ _ _ _ w1489Complete w1490Window (by decide +kernel)
theorem gap_at_least_three_w1490 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1490U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1490Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1490PrimeQ
#print axioms w1490Window
#print axioms gap_at_least_three_w1490
end Erdos287
