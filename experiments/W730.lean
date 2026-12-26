module
public import W729
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w730P : Nat := 4425539
def w730H : Nat := w730P^509
def w730N : Nat := 2*w730H
def w730Q : Nat := w730N+1
def w730U : Nat := 13590*(w730N/5000)
private theorem w730BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w730BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w730BasePrime170213 : Nat.Prime 170213 := by norm_num
private theorem w730BasePrime4425539 : Nat.Prime 4425539 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(170213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w730BasePrime2 | exact w730BasePrime13 | exact w730BasePrime170213
  · decide +kernel
theorem w730PrimeP : w730P.Prime := w730BasePrime4425539
theorem w730PrimeQ : w730Q.Prime :=
  prime_power_pocklington_fast w730P 509 w730Q 2 w730PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w730Window : intervalExcluded (w730N+1) w730U :=
  prime_power_adjacent_window w730P 508 w730Q w730N w730U 5 2
    w730PrimeP w730PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w730Complete : intervalExcluded 2 w730U :=
  intervalExcluded_join _ _ _ _ w729Complete w730Window (by decide +kernel)
theorem gap_at_least_three_w730 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w730U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w730Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w730PrimeQ
#print axioms w730Window
#print axioms gap_at_least_three_w730
end Erdos287
