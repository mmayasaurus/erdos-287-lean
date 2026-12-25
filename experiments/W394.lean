module
public import W393
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w394P : Nat := 2194613
def w394H : Nat := w394P^524
def w394N : Nat := 2*w394H
def w394Q : Nat := w394N-1
def w394U : Nat := 13590*(w394Q/5000)
private theorem w394BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w394BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w394BasePrime11197 : Nat.Prime 11197 := by norm_num
private theorem w394BasePrime2194613 : Nat.Prime 2194613 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,2),(11197,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w394BasePrime2 | exact w394BasePrime7 | exact w394BasePrime11197
  · decide +kernel
theorem w394PrimeP : w394P.Prime := w394BasePrime2194613
theorem w394PrimeQ : w394Q.Prime :=
  companion_pair_pocklington w394P 524 w394Q w394N 9 11041 w394PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w394Window : intervalExcluded (w394Q+1) w394U :=
  prime_power_adjacent_window_both w394Q 0 w394P 523 w394Q w394U 2 5
    w394PrimeQ w394PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w394Complete : intervalExcluded 2 w394U :=
  intervalExcluded_join _ _ _ _ w393Complete w394Window (by decide +kernel)
theorem gap_at_least_three_w394 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w394U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w394Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w394PrimeQ
#print axioms w394Window
#print axioms gap_at_least_three_w394
end Erdos287
