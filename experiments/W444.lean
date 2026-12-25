module
public import W443
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w444P : Nat := 137491796887
def w444H : Nat := w444P^299
def w444N : Nat := 8*w444H
def w444Q : Nat := w444N-1
def w444U : Nat := 13590*(w444Q/5000)
private theorem w444BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w444BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w444BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w444BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w444BasePrime661 : Nat.Prime 661 := by norm_num
private theorem w444BasePrime11083 : Nat.Prime 11083 := by norm_num
private theorem w444BasePrime1347958793 : Nat.Prime 1347958793 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(23,1),(661,1),(11083,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w444BasePrime2 | exact w444BasePrime23 | exact w444BasePrime661 | exact w444BasePrime11083
  · decide +kernel
private theorem w444BasePrime137491796887 : Nat.Prime 137491796887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(17,1),(1347958793,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w444BasePrime2 | exact w444BasePrime3 | exact w444BasePrime17 | exact w444BasePrime1347958793
  · decide +kernel
theorem w444PrimeP : w444P.Prime := w444BasePrime137491796887
theorem w444PrimeQ : w444Q.Prime :=
  companion_pair_pocklington w444P 299 w444Q w444N 3 11068 w444PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w444Window : intervalExcluded (w444Q+1) w444U :=
  prime_power_adjacent_window_both w444Q 0 w444P 298 w444Q w444U 2 21
    w444PrimeQ w444PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w444Complete : intervalExcluded 2 w444U :=
  intervalExcluded_join _ _ _ _ w443Complete w444Window (by decide +kernel)
theorem gap_at_least_three_w444 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w444U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w444Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w444PrimeQ
#print axioms w444Window
#print axioms gap_at_least_three_w444
end Erdos287
