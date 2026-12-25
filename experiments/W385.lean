module
public import W384
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w385P : Nat := 43168459
def w385H : Nat := w385P^435
def w385N : Nat := 2*w385H
def w385Q : Nat := w385N-1
def w385U : Nat := 13590*(w385Q/5000)
private theorem w385BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w385BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w385BasePrime1291 : Nat.Prime 1291 := by norm_num
private theorem w385BasePrime5573 : Nat.Prime 5573 := by norm_num
private theorem w385BasePrime43168459 : Nat.Prime 43168459 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(1291,1),(5573,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w385BasePrime2 | exact w385BasePrime3 | exact w385BasePrime1291 | exact w385BasePrime5573
  · decide +kernel
theorem w385PrimeP : w385P.Prime := w385BasePrime43168459
theorem w385PrimeQ : w385Q.Prime :=
  companion_pair_pocklington w385P 435 w385Q w385N 3 11036 w385PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w385Window : intervalExcluded (w385Q+1) w385U :=
  prime_power_adjacent_window_both w385Q 0 w385P 434 w385Q w385U 2 5
    w385PrimeQ w385PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w385Complete : intervalExcluded 2 w385U :=
  intervalExcluded_join _ _ _ _ w384Complete w385Window (by decide +kernel)
theorem gap_at_least_three_w385 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w385U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w385Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w385PrimeQ
#print axioms w385Window
#print axioms gap_at_least_three_w385
end Erdos287
