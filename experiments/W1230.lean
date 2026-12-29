module
public import W1229
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1230P : Nat := 3383852287
def w1230H : Nat := w1230P^365
def w1230N : Nat := 6*w1230H
def w1230Q : Nat := w1230N+1
def w1230U : Nat := 13590*(w1230N/5000)
private theorem w1230BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1230BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1230BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1230BasePrime1783 : Nat.Prime 1783 := by norm_num
private theorem w1230BasePrime4721 : Nat.Prime 4721 := by norm_num
private theorem w1230BasePrime3383852287 : Nat.Prime 3383852287 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(67,1),(1783,1),(4721,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1230BasePrime2 | exact w1230BasePrime3 | exact w1230BasePrime67 | exact w1230BasePrime1783 | exact w1230BasePrime4721
  · decide +kernel
theorem w1230PrimeP : w1230P.Prime := w1230BasePrime3383852287
theorem w1230PrimeQ : w1230Q.Prime :=
  prime_power_pocklington_fast w1230P 365 w1230Q 2 w1230PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1230Window : intervalExcluded (w1230N+1) w1230U :=
  prime_power_adjacent_window w1230P 364 w1230Q w1230N w1230U 16 2
    w1230PrimeP w1230PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1230Complete : intervalExcluded 2 w1230U :=
  intervalExcluded_join _ _ _ _ w1229Complete w1230Window (by decide +kernel)
theorem gap_at_least_three_w1230 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1230U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1230Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1230PrimeQ
#print axioms w1230Window
#print axioms gap_at_least_three_w1230
end Erdos287
