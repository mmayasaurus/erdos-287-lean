module
public import W233
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w234P : Nat := 4445227
def w234H : Nat := w234P^495
def w234N : Nat := 4*w234H
def w234Q : Nat := w234N+1
def w234U : Nat := 13590*(w234N/5000)
private theorem w234BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w234BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w234BasePrime263 : Nat.Prime 263 := by norm_num
private theorem w234BasePrime313 : Nat.Prime 313 := by norm_num
private theorem w234BasePrime4445227 : Nat.Prime 4445227 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(263,1),(313,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w234BasePrime2 | exact w234BasePrime3 | exact w234BasePrime263 | exact w234BasePrime313
  · decide +kernel
theorem w234PrimeP : w234P.Prime := w234BasePrime4445227
theorem w234PrimeQ : w234Q.Prime :=
  prime_power_pocklington_fast w234P 495 w234Q 2 w234PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w234Window : intervalExcluded (w234N+1) w234U :=
  prime_power_adjacent_window w234P 494 w234Q w234N w234U 10 2
    w234PrimeP w234PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w234Complete : intervalExcluded 2 w234U :=
  intervalExcluded_join _ _ _ _ w233Complete w234Window (by decide +kernel)
theorem gap_at_least_three_w234 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w234U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w234Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w234PrimeQ
#print axioms w234Window
#print axioms gap_at_least_three_w234
end Erdos287
