module
public import W753
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w754P : Nat := 69262741
def w754H : Nat := w754P^432
def w754N : Nat := 2*w754H
def w754Q : Nat := w754N-1
def w754U : Nat := 13590*(w754Q/5000)
private theorem w754BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w754BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w754BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w754BasePrime449 : Nat.Prime 449 := by norm_num
private theorem w754BasePrime857 : Nat.Prime 857 := by norm_num
private theorem w754BasePrime69262741 : Nat.Prime 69262741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,2),(5,1),(449,1),(857,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w754BasePrime2 | exact w754BasePrime3 | exact w754BasePrime5 | exact w754BasePrime449 | exact w754BasePrime857
  · decide +kernel
theorem w754PrimeP : w754P.Prime := w754BasePrime69262741
theorem w754PrimeQ : w754Q.Prime :=
  companion_pair_pocklington w754P 432 w754Q w754N 9 11254 w754PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w754Window : intervalExcluded (w754Q+1) w754U :=
  prime_power_adjacent_window_both w754Q 0 w754P 431 w754Q w754U 2 5
    w754PrimeQ w754PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w754Complete : intervalExcluded 2 w754U :=
  intervalExcluded_join _ _ _ _ w753Complete w754Window (by decide +kernel)
theorem gap_at_least_three_w754 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w754U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w754Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w754PrimeQ
#print axioms w754Window
#print axioms gap_at_least_three_w754
end Erdos287
