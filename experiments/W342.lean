module
public import W341
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w342P : Nat := 1731857
def w342H : Nat := w342P^531
def w342N : Nat := 4*w342H
def w342Q : Nat := w342N-1
def w342U : Nat := 13590*(w342Q/5000)
private theorem w342BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w342BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w342BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w342BasePrime1731857 : Nat.Prime 1731857 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(7,2),(47,2)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w342BasePrime2 | exact w342BasePrime7 | exact w342BasePrime47
  · decide +kernel
theorem w342PrimeP : w342P.Prime := w342BasePrime1731857
theorem w342PrimeQ : w342Q.Prime :=
  companion_pair_pocklington w342P 531 w342Q w342N 4 11008 w342PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w342Window : intervalExcluded (w342Q+1) w342U :=
  prime_power_adjacent_window_both w342Q 0 w342P 530 w342Q w342U 2 10
    w342PrimeQ w342PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w342Complete : intervalExcluded 2 w342U :=
  intervalExcluded_join _ _ _ _ w341Complete w342Window (by decide +kernel)
theorem gap_at_least_three_w342 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w342U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w342Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w342PrimeQ
#print axioms w342Window
#print axioms gap_at_least_three_w342
end Erdos287
