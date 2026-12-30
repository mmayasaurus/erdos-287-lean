module
public import W1365
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1366P : Nat := 12969246478511
def w1366H : Nat := w1366P^267
def w1366N : Nat := 4*w1366H
def w1366Q : Nat := w1366N-1
def w1366U : Nat := 13590*(w1366Q/5000)
private theorem w1366BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1366BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1366BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1366BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1366BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1366BasePrime46861 : Nat.Prime 46861 := by norm_num
private theorem w1366BasePrime3842603 : Nat.Prime 3842603 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(41,1),(46861,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1366BasePrime2 | exact w1366BasePrime41 | exact w1366BasePrime46861
  · decide +kernel
private theorem w1366BasePrime53796443 : Nat.Prime 53796443 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(3842603,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1366BasePrime2 | exact w1366BasePrime7 | exact w1366BasePrime3842603
  · decide +kernel
private theorem w1366BasePrime185274949693 : Nat.Prime 185274949693 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(41,1),(53796443,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1366BasePrime2 | exact w1366BasePrime3 | exact w1366BasePrime7 | exact w1366BasePrime41 | exact w1366BasePrime53796443
  · decide +kernel
private theorem w1366BasePrime12969246478511 : Nat.Prime 12969246478511 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(7,1),(185274949693,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1366BasePrime2 | exact w1366BasePrime5 | exact w1366BasePrime7 | exact w1366BasePrime185274949693
  · decide +kernel
theorem w1366PrimeP : w1366P.Prime := w1366BasePrime12969246478511
theorem w1366PrimeQ : w1366Q.Prime :=
  companion_pair_pocklington w1366P 267 w1366Q w1366N 3 11634 w1366PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1366Window : intervalExcluded (w1366Q+1) w1366U :=
  prime_power_adjacent_window_both w1366Q 0 w1366P 266 w1366Q w1366U 2 10
    w1366PrimeQ w1366PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1366Complete : intervalExcluded 2 w1366U :=
  intervalExcluded_join _ _ _ _ w1365Complete w1366Window (by decide +kernel)
theorem gap_at_least_three_w1366 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1366U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1366Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1366PrimeQ
#print axioms w1366Window
#print axioms gap_at_least_three_w1366
end Erdos287
