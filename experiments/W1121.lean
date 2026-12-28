module
public import W1120
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1121P : Nat := 105180137
def w1121H : Nat := w1121P^431
def w1121N : Nat := 4*w1121H
def w1121Q : Nat := w1121N-1
def w1121U : Nat := 13590*(w1121Q/5000)
private theorem w1121BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1121BasePrime1871 : Nat.Prime 1871 := by norm_num
private theorem w1121BasePrime7027 : Nat.Prime 7027 := by norm_num
private theorem w1121BasePrime105180137 : Nat.Prime 105180137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(1871,1),(7027,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1121BasePrime2 | exact w1121BasePrime1871 | exact w1121BasePrime7027
  · decide +kernel
theorem w1121PrimeP : w1121P.Prime := w1121BasePrime105180137
theorem w1121PrimeQ : w1121Q.Prime :=
  companion_pair_pocklington w1121P 431 w1121Q w1121N 4 11489 w1121PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1121Window : intervalExcluded (w1121Q+1) w1121U :=
  prime_power_adjacent_window_both w1121Q 0 w1121P 430 w1121Q w1121U 2 10
    w1121PrimeQ w1121PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1121Complete : intervalExcluded 2 w1121U :=
  intervalExcluded_join _ _ _ _ w1120Complete w1121Window (by decide +kernel)
theorem gap_at_least_three_w1121 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1121U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1121Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1121PrimeQ
#print axioms w1121Window
#print axioms gap_at_least_three_w1121
end Erdos287
