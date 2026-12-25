module
public import W405
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w406P : Nat := 9631247
def w406H : Nat := w406P^476
def w406N : Nat := 2*w406H
def w406Q : Nat := w406N-1
def w406U : Nat := 13590*(w406Q/5000)
private theorem w406BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w406BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w406BasePrime49139 : Nat.Prime 49139 := by norm_num
private theorem w406BasePrime4815623 : Nat.Prime 4815623 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,2),(49139,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w406BasePrime2 | exact w406BasePrime7 | exact w406BasePrime49139
  · decide +kernel
private theorem w406BasePrime9631247 : Nat.Prime 9631247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(4815623,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w406BasePrime2 | exact w406BasePrime4815623
  · decide +kernel
theorem w406PrimeP : w406P.Prime := w406BasePrime9631247
theorem w406PrimeQ : w406Q.Prime :=
  companion_pair_pocklington w406P 476 w406Q w406N 5 11045 w406PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w406Window : intervalExcluded (w406Q+1) w406U :=
  prime_power_adjacent_window_both w406Q 0 w406P 475 w406Q w406U 2 5
    w406PrimeQ w406PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w406Complete : intervalExcluded 2 w406U :=
  intervalExcluded_join _ _ _ _ w405Complete w406Window (by decide +kernel)
theorem gap_at_least_three_w406 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w406U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w406Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w406PrimeQ
#print axioms w406Window
#print axioms gap_at_least_three_w406
end Erdos287
