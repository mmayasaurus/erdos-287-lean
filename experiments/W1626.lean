module
public import W1625
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1626P : Nat := 39789403
def w1626H : Nat := w1626P^467
def w1626N : Nat := 6*w1626H
def w1626Q : Nat := w1626N-1
def w1626U : Nat := 13590*(w1626Q/5000)
private theorem w1626BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1626BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1626BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1626BasePrime373 : Nat.Prime 373 := by norm_num
private theorem w1626BasePrime773 : Nat.Prime 773 := by norm_num
private theorem w1626BasePrime39789403 : Nat.Prime 39789403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(23,1),(373,1),(773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1626BasePrime2 | exact w1626BasePrime3 | exact w1626BasePrime23 | exact w1626BasePrime373 | exact w1626BasePrime773
  · decide +kernel
theorem w1626PrimeP : w1626P.Prime := w1626BasePrime39789403
theorem w1626PrimeQ : w1626Q.Prime :=
  companion_pair_pocklington w1626P 467 w1626Q w1626N 4 11794 w1626PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1626Window : intervalExcluded (w1626Q+1) w1626U :=
  prime_power_adjacent_window_both w1626Q 0 w1626P 466 w1626Q w1626U 2 16
    w1626PrimeQ w1626PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1626Complete : intervalExcluded 2 w1626U :=
  intervalExcluded_join _ _ _ _ w1625Complete w1626Window (by decide +kernel)
theorem gap_at_least_three_w1626 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1626U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1626Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1626PrimeQ
#print axioms w1626Window
#print axioms gap_at_least_three_w1626
end Erdos287
