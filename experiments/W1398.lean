module
public import W1397
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1398P : Nat := 5274611
def w1398H : Nat := w1398P^522
def w1398N : Nat := 2*w1398H
def w1398Q : Nat := w1398N-1
def w1398U : Nat := 13590*(w1398Q/5000)
private theorem w1398BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1398BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1398BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1398BasePrime47951 : Nat.Prime 47951 := by norm_num
private theorem w1398BasePrime5274611 : Nat.Prime 5274611 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(11,1),(47951,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1398BasePrime2 | exact w1398BasePrime5 | exact w1398BasePrime11 | exact w1398BasePrime47951
  · decide +kernel
theorem w1398PrimeP : w1398P.Prime := w1398BasePrime5274611
theorem w1398PrimeQ : w1398Q.Prime :=
  companion_pair_pocklington w1398P 522 w1398Q w1398N 15 11659 w1398PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1398Window : intervalExcluded (w1398Q+1) w1398U :=
  prime_power_adjacent_window_both w1398Q 0 w1398P 521 w1398Q w1398U 2 5
    w1398PrimeQ w1398PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1398Complete : intervalExcluded 2 w1398U :=
  intervalExcluded_join _ _ _ _ w1397Complete w1398Window (by decide +kernel)
theorem gap_at_least_three_w1398 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1398U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1398Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1398PrimeQ
#print axioms w1398Window
#print axioms gap_at_least_three_w1398
end Erdos287
