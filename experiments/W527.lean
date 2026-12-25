module
public import W526
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w527P : Nat := 16160567
def w527H : Nat := w527P^464
def w527N : Nat := 2*w527H
def w527Q : Nat := w527N-1
def w527U : Nat := 13590*(w527Q/5000)
private theorem w527BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w527BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w527BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w527BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w527BasePrime821 : Nat.Prime 821 := by norm_num
private theorem w527BasePrime8080283 : Nat.Prime 8080283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(19,1),(37,1),(821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w527BasePrime2 | exact w527BasePrime7 | exact w527BasePrime19 | exact w527BasePrime37 | exact w527BasePrime821
  · decide +kernel
private theorem w527BasePrime16160567 : Nat.Prime 16160567 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(8080283,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w527BasePrime2 | exact w527BasePrime8080283
  · decide +kernel
theorem w527PrimeP : w527P.Prime := w527BasePrime16160567
theorem w527PrimeQ : w527Q.Prime :=
  companion_pair_pocklington w527P 464 w527Q w527N 5 11113 w527PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w527Window : intervalExcluded (w527Q+1) w527U :=
  prime_power_adjacent_window_both w527Q 0 w527P 463 w527Q w527U 2 5
    w527PrimeQ w527PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w527Complete : intervalExcluded 2 w527U :=
  intervalExcluded_join _ _ _ _ w526Complete w527Window (by decide +kernel)
theorem gap_at_least_three_w527 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w527U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w527Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w527PrimeQ
#print axioms w527Window
#print axioms gap_at_least_three_w527
end Erdos287
