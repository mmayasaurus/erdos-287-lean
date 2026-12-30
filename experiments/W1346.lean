module
public import W1345
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1346P : Nat := 31693989159331
def w1346H : Nat := w1346P^259
def w1346N : Nat := 8*w1346H
def w1346Q : Nat := w1346N-1
def w1346U : Nat := 13590*(w1346Q/5000)
private theorem w1346BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1346BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1346BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1346BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1346BasePrime199 : Nat.Prime 199 := by norm_num
private theorem w1346BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1346BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1346BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1346BasePrime601 : Nat.Prime 601 := by norm_num
private theorem w1346BasePrime52047803 : Nat.Prime 52047803 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(43,1),(53,1),(601,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1346BasePrime2 | exact w1346BasePrime19 | exact w1346BasePrime43 | exact w1346BasePrime53 | exact w1346BasePrime601
  · decide +kernel
private theorem w1346BasePrime62145076783 : Nat.Prime 62145076783 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(199,1),(52047803,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1346BasePrime2 | exact w1346BasePrime3 | exact w1346BasePrime199 | exact w1346BasePrime52047803
  · decide +kernel
private theorem w1346BasePrime31693989159331 : Nat.Prime 31693989159331 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(5,1),(17,1),(62145076783,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1346BasePrime2 | exact w1346BasePrime3 | exact w1346BasePrime5 | exact w1346BasePrime17 | exact w1346BasePrime62145076783
  · decide +kernel
theorem w1346PrimeP : w1346P.Prime := w1346BasePrime31693989159331
theorem w1346PrimeQ : w1346Q.Prime :=
  companion_pair_pocklington w1346P 259 w1346Q w1346N 3 11620 w1346PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1346Window : intervalExcluded (w1346Q+1) w1346U :=
  prime_power_adjacent_window_both w1346Q 0 w1346P 258 w1346Q w1346U 2 21
    w1346PrimeQ w1346PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1346Complete : intervalExcluded 2 w1346U :=
  intervalExcluded_join _ _ _ _ w1345Complete w1346Window (by decide +kernel)
theorem gap_at_least_three_w1346 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1346U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1346Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1346PrimeQ
#print axioms w1346Window
#print axioms gap_at_least_three_w1346
end Erdos287
