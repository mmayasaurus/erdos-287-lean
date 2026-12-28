module
public import W1173
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1174P : Nat := 27818228074319
def w1174H : Nat := w1174P^258
def w1174N : Nat := 2*w1174H
def w1174Q : Nat := w1174N-1
def w1174U : Nat := 13590*(w1174Q/5000)
private theorem w1174BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1174BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1174BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1174BasePrime3529 : Nat.Prime 3529 := by norm_num
private theorem w1174BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1174BasePrime62401 : Nat.Prime 62401 := by norm_num
private theorem w1174BasePrime1123219 : Nat.Prime 1123219 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(62401,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1174BasePrime2 | exact w1174BasePrime3 | exact w1174BasePrime62401
  · decide +kernel
private theorem w1174BasePrime27818228074319 : Nat.Prime 27818228074319 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(11,2),(29,1),(3529,1),(1123219,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1174BasePrime2 | exact w1174BasePrime11 | exact w1174BasePrime29 | exact w1174BasePrime3529 | exact w1174BasePrime1123219
  · decide +kernel
theorem w1174PrimeP : w1174P.Prime := w1174BasePrime27818228074319
theorem w1174PrimeQ : w1174Q.Prime :=
  companion_pair_pocklington w1174P 258 w1174Q w1174N 15 11525 w1174PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1174Window : intervalExcluded (w1174Q+1) w1174U :=
  prime_power_adjacent_window_both w1174Q 0 w1174P 257 w1174Q w1174U 2 5
    w1174PrimeQ w1174PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1174Complete : intervalExcluded 2 w1174U :=
  intervalExcluded_join _ _ _ _ w1173Complete w1174Window (by decide +kernel)
theorem gap_at_least_three_w1174 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1174U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1174Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1174PrimeQ
#print axioms w1174Window
#print axioms gap_at_least_three_w1174
end Erdos287
