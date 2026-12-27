module
public import W866
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w867P : Nat := 7674911
def w867H : Nat := w867P^495
def w867N : Nat := 2*w867H
def w867Q : Nat := w867N+1
def w867U : Nat := 13590*(w867N/5000)
private theorem w867BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w867BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w867BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w867BasePrime20743 : Nat.Prime 20743 := by norm_num
private theorem w867BasePrime7674911 : Nat.Prime 7674911 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(5,1),(37,1),(20743,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w867BasePrime2 | exact w867BasePrime5 | exact w867BasePrime37 | exact w867BasePrime20743
  · decide +kernel
theorem w867PrimeP : w867P.Prime := w867BasePrime7674911
theorem w867PrimeQ : w867Q.Prime :=
  prime_power_pocklington_fast w867P 495 w867Q 2 w867PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w867Window : intervalExcluded (w867N+1) w867U :=
  prime_power_adjacent_window w867P 494 w867Q w867N w867U 5 2
    w867PrimeP w867PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w867Complete : intervalExcluded 2 w867U :=
  intervalExcluded_join _ _ _ _ w866Complete w867Window (by decide +kernel)
theorem gap_at_least_three_w867 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w867U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w867Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w867PrimeQ
#print axioms w867Window
#print axioms gap_at_least_three_w867
end Erdos287
