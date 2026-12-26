module
public import W769
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w770P : Nat := 82983569
def w770H : Nat := w770P^428
def w770N : Nat := 2*w770H
def w770Q : Nat := w770N-1
def w770U : Nat := 13590*(w770Q/5000)
private theorem w770BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w770BasePrime359 : Nat.Prime 359 := by norm_num
private theorem w770BasePrime14447 : Nat.Prime 14447 := by norm_num
private theorem w770BasePrime82983569 : Nat.Prime 82983569 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(359,1),(14447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w770BasePrime2 | exact w770BasePrime359 | exact w770BasePrime14447
  · decide +kernel
theorem w770PrimeP : w770P.Prime := w770BasePrime82983569
theorem w770PrimeQ : w770Q.Prime :=
  companion_pair_pocklington w770P 428 w770Q w770N 5 11262 w770PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w770Window : intervalExcluded (w770Q+1) w770U :=
  prime_power_adjacent_window_both w770Q 0 w770P 427 w770Q w770U 2 5
    w770PrimeQ w770PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w770Complete : intervalExcluded 2 w770U :=
  intervalExcluded_join _ _ _ _ w769Complete w770Window (by decide +kernel)
theorem gap_at_least_three_w770 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w770U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w770Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w770PrimeQ
#print axioms w770Window
#print axioms gap_at_least_three_w770
end Erdos287
