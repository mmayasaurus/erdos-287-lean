module
public import W1595
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1596P : Nat := 6495323
def w1596H : Nat := w1596P^520
def w1596N : Nat := 6*w1596H
def w1596Q : Nat := w1596N+1
def w1596U : Nat := 13590*(w1596N/5000)
private theorem w1596BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1596BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1596BasePrime75527 : Nat.Prime 75527 := by norm_num
private theorem w1596BasePrime6495323 : Nat.Prime 6495323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(43,1),(75527,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1596BasePrime2 | exact w1596BasePrime43 | exact w1596BasePrime75527
  · decide +kernel
theorem w1596PrimeP : w1596P.Prime := w1596BasePrime6495323
theorem w1596PrimeQ : w1596Q.Prime :=
  prime_power_pocklington_fast w1596P 520 w1596Q 2 w1596PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1596Window : intervalExcluded (w1596N+1) w1596U :=
  prime_power_adjacent_window w1596P 519 w1596Q w1596N w1596U 16 2
    w1596PrimeP w1596PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1596Complete : intervalExcluded 2 w1596U :=
  intervalExcluded_join _ _ _ _ w1595Complete w1596Window (by decide +kernel)
theorem gap_at_least_three_w1596 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1596U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1596Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1596PrimeQ
#print axioms w1596Window
#print axioms gap_at_least_three_w1596
end Erdos287
