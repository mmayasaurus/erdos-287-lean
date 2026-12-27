module
public import W1063
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1064P : Nat := 5096716673
def w1064H : Nat := w1064P^355
def w1064N : Nat := 6*w1064H
def w1064Q : Nat := w1064N+1
def w1064U : Nat := 13590*(w1064N/5000)
private theorem w1064BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1064BasePrime659 : Nat.Prime 659 := by norm_num
private theorem w1064BasePrime30211 : Nat.Prime 30211 := by norm_num
private theorem w1064BasePrime39818099 : Nat.Prime 39818099 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(659,1),(30211,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1064BasePrime2 | exact w1064BasePrime659 | exact w1064BasePrime30211
  · decide +kernel
private theorem w1064BasePrime5096716673 : Nat.Prime 5096716673 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,7),(39818099,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1064BasePrime2 | exact w1064BasePrime39818099
  · decide +kernel
theorem w1064PrimeP : w1064P.Prime := w1064BasePrime5096716673
theorem w1064PrimeQ : w1064Q.Prime :=
  prime_power_pocklington_fast w1064P 355 w1064Q 2 w1064PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1064Window : intervalExcluded (w1064N+1) w1064U :=
  prime_power_adjacent_window w1064P 354 w1064Q w1064N w1064U 16 2
    w1064PrimeP w1064PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1064Complete : intervalExcluded 2 w1064U :=
  intervalExcluded_join _ _ _ _ w1063Complete w1064Window (by decide +kernel)
theorem gap_at_least_three_w1064 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1064U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1064Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1064PrimeQ
#print axioms w1064Window
#print axioms gap_at_least_three_w1064
end Erdos287
