module
public import W1010
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1011P : Nat := 5653931
def w1011H : Nat := w1011P^509
def w1011N : Nat := 2*w1011H
def w1011Q : Nat := w1011N+1
def w1011U : Nat := 13590*(w1011N/5000)
private theorem w1011BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1011BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1011BasePrime565393 : Nat.Prime 565393 := by norm_num
private theorem w1011BasePrime5653931 : Nat.Prime 5653931 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(565393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1011BasePrime2 | exact w1011BasePrime5 | exact w1011BasePrime565393
  · decide +kernel
theorem w1011PrimeP : w1011P.Prime := w1011BasePrime5653931
theorem w1011PrimeQ : w1011Q.Prime :=
  prime_power_pocklington_fast w1011P 509 w1011Q 2 w1011PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1011Window : intervalExcluded (w1011N+1) w1011U :=
  prime_power_adjacent_window w1011P 508 w1011Q w1011N w1011U 5 2
    w1011PrimeP w1011PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1011Complete : intervalExcluded 2 w1011U :=
  intervalExcluded_join _ _ _ _ w1010Complete w1011Window (by decide +kernel)
theorem gap_at_least_three_w1011 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1011U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1011Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1011PrimeQ
#print axioms w1011Window
#print axioms gap_at_least_three_w1011
end Erdos287
