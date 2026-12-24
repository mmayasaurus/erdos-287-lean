module
public import W226
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w227P : Nat := 4019753
def w227H : Nat := w227P^498
def w227N : Nat := 4*w227H
def w227Q : Nat := w227N+1
def w227U : Nat := 13590*(w227N/5000)
private theorem w227BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w227BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w227BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w227BasePrime2687 : Nat.Prime 2687 := by norm_num
private theorem w227BasePrime4019753 : Nat.Prime 4019753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(11,1),(17,1),(2687,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w227BasePrime2 | exact w227BasePrime11 | exact w227BasePrime17 | exact w227BasePrime2687
  · decide +kernel
theorem w227PrimeP : w227P.Prime := w227BasePrime4019753
theorem w227PrimeQ : w227Q.Prime :=
  prime_power_pocklington_fast w227P 498 w227Q 2 w227PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w227Window : intervalExcluded (w227N+1) w227U :=
  prime_power_adjacent_window w227P 497 w227Q w227N w227U 10 2
    w227PrimeP w227PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w227Complete : intervalExcluded 2 w227U :=
  intervalExcluded_join _ _ _ _ w226Complete w227Window (by decide +kernel)
theorem gap_at_least_three_w227 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w227U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w227Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w227PrimeQ
#print axioms w227Window
#print axioms gap_at_least_three_w227
end Erdos287
