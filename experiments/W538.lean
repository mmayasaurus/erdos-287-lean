module
public import W537
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w538P : Nat := 3879721
def w538H : Nat := w538P^508
def w538N : Nat := 2*w538H
def w538Q : Nat := w538N-1
def w538U : Nat := 13590*(w538Q/5000)
private theorem w538BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w538BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w538BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w538BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w538BasePrime829 : Nat.Prime 829 := by norm_num
private theorem w538BasePrime3879721 : Nat.Prime 3879721 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(5,1),(13,1),(829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w538BasePrime2 | exact w538BasePrime3 | exact w538BasePrime5 | exact w538BasePrime13 | exact w538BasePrime829
  · decide +kernel
theorem w538PrimeP : w538P.Prime := w538BasePrime3879721
theorem w538PrimeQ : w538Q.Prime :=
  companion_pair_pocklington w538P 508 w538Q w538N 15 11121 w538PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w538Window : intervalExcluded (w538Q+1) w538U :=
  prime_power_adjacent_window_both w538Q 0 w538P 507 w538Q w538U 2 5
    w538PrimeQ w538PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w538Complete : intervalExcluded 2 w538U :=
  intervalExcluded_join _ _ _ _ w537Complete w538Window (by decide +kernel)
theorem gap_at_least_three_w538 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w538U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w538Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w538PrimeQ
#print axioms w538Window
#print axioms gap_at_least_three_w538
end Erdos287
