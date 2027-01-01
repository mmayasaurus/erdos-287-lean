module
public import W1739
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1740P : Nat := 1284291389267
def w1740H : Nat := w1740P^295
def w1740N : Nat := 2*w1740H
def w1740Q : Nat := w1740N+1
def w1740U : Nat := 13590*(w1740N/5000)
private theorem w1740BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1740BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1740BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1740BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1740BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1740BasePrime479 : Nat.Prime 479 := by norm_num
private theorem w1740BasePrime499 : Nat.Prime 499 := by norm_num
private theorem w1740BasePrime233762539 : Nat.Prime 233762539 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(163,1),(479,1),(499,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1740BasePrime2 | exact w1740BasePrime3 | exact w1740BasePrime163 | exact w1740BasePrime479 | exact w1740BasePrime499
  · decide +kernel
private theorem w1740BasePrime1284291389267 : Nat.Prime 1284291389267 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(41,1),(67,1),(233762539,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1740BasePrime2 | exact w1740BasePrime41 | exact w1740BasePrime67 | exact w1740BasePrime233762539
  · decide +kernel
theorem w1740PrimeP : w1740P.Prime := w1740BasePrime1284291389267
theorem w1740PrimeQ : w1740Q.Prime :=
  prime_power_pocklington_fast w1740P 295 w1740Q 2 w1740PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1740Window : intervalExcluded (w1740N+1) w1740U :=
  prime_power_adjacent_window w1740P 294 w1740Q w1740N w1740U 5 2
    w1740PrimeP w1740PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1740Complete : intervalExcluded 2 w1740U :=
  intervalExcluded_join _ _ _ _ w1739Complete w1740Window (by decide +kernel)
theorem gap_at_least_three_w1740 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1740U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1740Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1740PrimeQ
#print axioms w1740Window
#print axioms gap_at_least_three_w1740
end Erdos287
