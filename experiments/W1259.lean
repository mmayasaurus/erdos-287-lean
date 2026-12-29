module
public import W1258
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1259P : Nat := 7634999
def w1259H : Nat := w1259P^506
def w1259N : Nat := 2*w1259H
def w1259Q : Nat := w1259N-1
def w1259U : Nat := 13590*(w1259Q/5000)
private theorem w1259BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1259BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1259BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1259BasePrime28703 : Nat.Prime 28703 := by norm_num
private theorem w1259BasePrime7634999 : Nat.Prime 7634999 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(19,1),(28703,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1259BasePrime2 | exact w1259BasePrime7 | exact w1259BasePrime19 | exact w1259BasePrime28703
  · decide +kernel
theorem w1259PrimeP : w1259P.Prime := w1259BasePrime7634999
theorem w1259PrimeQ : w1259Q.Prime :=
  companion_pair_pocklington w1259P 506 w1259Q w1259N 9 11572 w1259PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1259Window : intervalExcluded (w1259Q+1) w1259U :=
  prime_power_adjacent_window_both w1259Q 0 w1259P 505 w1259Q w1259U 2 5
    w1259PrimeQ w1259PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1259Complete : intervalExcluded 2 w1259U :=
  intervalExcluded_join _ _ _ _ w1258Complete w1259Window (by decide +kernel)
theorem gap_at_least_three_w1259 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1259U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1259Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1259PrimeQ
#print axioms w1259Window
#print axioms gap_at_least_three_w1259
end Erdos287
