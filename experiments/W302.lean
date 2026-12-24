module
public import W301
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w302P : Nat := 5369753
def w302H : Nat := w302P^491
def w302N : Nat := 6*w302H
def w302Q : Nat := w302N+1
def w302U : Nat := 13590*(w302N/5000)
private theorem w302BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w302BasePrime671219 : Nat.Prime 671219 := by norm_num
private theorem w302BasePrime5369753 : Nat.Prime 5369753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(671219,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w302BasePrime2 | exact w302BasePrime671219
  · decide +kernel
theorem w302PrimeP : w302P.Prime := w302BasePrime5369753
theorem w302PrimeQ : w302Q.Prime :=
  prime_power_pocklington_fast w302P 491 w302Q 2 w302PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w302Window : intervalExcluded (w302N+1) w302U :=
  prime_power_adjacent_window w302P 490 w302Q w302N w302U 16 2
    w302PrimeP w302PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w302Complete : intervalExcluded 2 w302U :=
  intervalExcluded_join _ _ _ _ w301Complete w302Window (by decide +kernel)
theorem gap_at_least_three_w302 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w302U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w302Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w302PrimeQ
#print axioms w302Window
#print axioms gap_at_least_three_w302
end Erdos287
