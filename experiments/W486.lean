module
public import W485
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w486P : Nat := 6169857410159
def w486H : Nat := w486P^261
def w486N : Nat := 2*w486H
def w486Q : Nat := w486N+1
def w486U : Nat := 13590*(w486N/5000)
private theorem w486BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w486BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w486BasePrime433 : Nat.Prime 433 := by norm_num
private theorem w486BasePrime12829 : Nat.Prime 12829 := by norm_num
private theorem w486BasePrime42719 : Nat.Prime 42719 := by norm_num
private theorem w486BasePrime6169857410159 : Nat.Prime 6169857410159 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(13,1),(433,1),(12829,1),(42719,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w486BasePrime2 | exact w486BasePrime13 | exact w486BasePrime433 | exact w486BasePrime12829 | exact w486BasePrime42719
  · decide +kernel
theorem w486PrimeP : w486P.Prime := w486BasePrime6169857410159
theorem w486PrimeQ : w486Q.Prime :=
  prime_power_pocklington_fast w486P 261 w486Q 2 w486PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w486Window : intervalExcluded (w486N+1) w486U :=
  prime_power_adjacent_window w486P 260 w486Q w486N w486U 5 2
    w486PrimeP w486PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w486Complete : intervalExcluded 2 w486U :=
  intervalExcluded_join _ _ _ _ w485Complete w486Window (by decide +kernel)
theorem gap_at_least_three_w486 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w486U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w486Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w486PrimeQ
#print axioms w486Window
#print axioms gap_at_least_three_w486
end Erdos287
