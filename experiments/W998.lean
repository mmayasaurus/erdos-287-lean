module
public import W997
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w998P : Nat := 8368421
def w998H : Nat := w998P^496
def w998N : Nat := 6*w998H
def w998Q : Nat := w998N+1
def w998U : Nat := 13590*(w998N/5000)
private theorem w998BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w998BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w998BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w998BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w998BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w998BasePrime8368421 : Nat.Prime 8368421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(17,1),(151,1),(163,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w998BasePrime2 | exact w998BasePrime5 | exact w998BasePrime17 | exact w998BasePrime151 | exact w998BasePrime163
  · decide +kernel
theorem w998PrimeP : w998P.Prime := w998BasePrime8368421
theorem w998PrimeQ : w998Q.Prime :=
  prime_power_pocklington_fast w998P 496 w998Q 2 w998PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w998Window : intervalExcluded (w998N+1) w998U :=
  prime_power_adjacent_window w998P 495 w998Q w998N w998U 16 2
    w998PrimeP w998PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w998Complete : intervalExcluded 2 w998U :=
  intervalExcluded_join _ _ _ _ w997Complete w998Window (by decide +kernel)
theorem gap_at_least_three_w998 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w998U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w998Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w998PrimeQ
#print axioms w998Window
#print axioms gap_at_least_three_w998
end Erdos287
