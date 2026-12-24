module
public import W249
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w250P : Nat := 801093571
def w250H : Nat := w250P^370
def w250N : Nat := 6*w250H
def w250Q : Nat := w250N+1
def w250U : Nat := 13590*(w250N/5000)
private theorem w250BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w250BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w250BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w250BasePrime1237 : Nat.Prime 1237 := by norm_num
private theorem w250BasePrime21587 : Nat.Prime 21587 := by norm_num
private theorem w250BasePrime801093571 : Nat.Prime 801093571 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(1237,1),(21587,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w250BasePrime2 | exact w250BasePrime3 | exact w250BasePrime5 | exact w250BasePrime1237 | exact w250BasePrime21587
  · decide +kernel
theorem w250PrimeP : w250P.Prime := w250BasePrime801093571
theorem w250PrimeQ : w250Q.Prime :=
  prime_power_pocklington_fast w250P 370 w250Q 2 w250PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w250Window : intervalExcluded (w250N+1) w250U :=
  prime_power_adjacent_window w250P 369 w250Q w250N w250U 16 2
    w250PrimeP w250PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w250Complete : intervalExcluded 2 w250U :=
  intervalExcluded_join _ _ _ _ w249Complete w250Window (by decide +kernel)
theorem gap_at_least_three_w250 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w250U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w250Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w250PrimeQ
#print axioms w250Window
#print axioms gap_at_least_three_w250
end Erdos287
