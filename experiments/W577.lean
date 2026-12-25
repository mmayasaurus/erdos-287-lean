module
public import W576
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w577P : Nat := 792505969
def w577H : Nat := w577P^377
def w577N : Nat := 2*w577H
def w577Q : Nat := w577N-1
def w577U : Nat := 13590*(w577Q/5000)
private theorem w577BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w577BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w577BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w577BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w577BasePrime3821 : Nat.Prime 3821 := by norm_num
private theorem w577BasePrime792505969 : Nat.Prime 792505969 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,4),(3,1),(29,1),(149,1),(3821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w577BasePrime2 | exact w577BasePrime3 | exact w577BasePrime29 | exact w577BasePrime149 | exact w577BasePrime3821
  · decide +kernel
theorem w577PrimeP : w577P.Prime := w577BasePrime792505969
theorem w577PrimeQ : w577Q.Prime :=
  companion_pair_pocklington w577P 377 w577Q w577N 3 11147 w577PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w577Window : intervalExcluded (w577Q+1) w577U :=
  prime_power_adjacent_window_both w577Q 0 w577P 376 w577Q w577U 2 5
    w577PrimeQ w577PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w577Complete : intervalExcluded 2 w577U :=
  intervalExcluded_join _ _ _ _ w576Complete w577Window (by decide +kernel)
theorem gap_at_least_three_w577 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w577U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w577Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w577PrimeQ
#print axioms w577Window
#print axioms gap_at_least_three_w577
end Erdos287
