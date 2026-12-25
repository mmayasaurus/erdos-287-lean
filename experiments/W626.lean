module
public import W625
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w626P : Nat := 29809777
def w626H : Nat := w626P^450
def w626N : Nat := 2*w626H
def w626Q : Nat := w626N-1
def w626U : Nat := 13590*(w626Q/5000)
private theorem w626BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w626BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w626BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w626BasePrime8747 : Nat.Prime 8747 := by norm_num
private theorem w626BasePrime29809777 : Nat.Prime 29809777 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(71,1),(8747,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w626BasePrime2 | exact w626BasePrime3 | exact w626BasePrime71 | exact w626BasePrime8747
  · decide +kernel
theorem w626PrimeP : w626P.Prime := w626BasePrime29809777
theorem w626PrimeQ : w626Q.Prime :=
  companion_pair_pocklington w626P 450 w626Q w626N 3 11176 w626PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w626Window : intervalExcluded (w626Q+1) w626U :=
  prime_power_adjacent_window_both w626Q 0 w626P 449 w626Q w626U 2 5
    w626PrimeQ w626PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w626Complete : intervalExcluded 2 w626U :=
  intervalExcluded_join _ _ _ _ w625Complete w626Window (by decide +kernel)
theorem gap_at_least_three_w626 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w626U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w626Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w626PrimeQ
#print axioms w626Window
#print axioms gap_at_least_three_w626
end Erdos287
