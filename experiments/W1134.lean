module
public import W1133
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1134P : Nat := 12257544421
def w1134H : Nat := w1134P^343
def w1134N : Nat := 8*w1134H
def w1134Q : Nat := w1134N-1
def w1134U : Nat := 13590*(w1134Q/5000)
private theorem w1134BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1134BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1134BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1134BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1134BasePrime562789 : Nat.Prime 562789 := by norm_num
private theorem w1134BasePrime12257544421 : Nat.Prime 12257544421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5,1),(11,2),(562789,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1134BasePrime2 | exact w1134BasePrime3 | exact w1134BasePrime5 | exact w1134BasePrime11 | exact w1134BasePrime562789
  · decide +kernel
theorem w1134PrimeP : w1134P.Prime := w1134BasePrime12257544421
theorem w1134PrimeQ : w1134Q.Prime :=
  companion_pair_pocklington w1134P 343 w1134Q w1134N 3 11499 w1134PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1134Window : intervalExcluded (w1134Q+1) w1134U :=
  prime_power_adjacent_window_both w1134Q 0 w1134P 342 w1134Q w1134U 2 21
    w1134PrimeQ w1134PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1134Complete : intervalExcluded 2 w1134U :=
  intervalExcluded_join _ _ _ _ w1133Complete w1134Window (by decide +kernel)
theorem gap_at_least_three_w1134 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1134U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1134Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1134PrimeQ
#print axioms w1134Window
#print axioms gap_at_least_three_w1134
end Erdos287
