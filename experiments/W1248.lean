module
public import W1247
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1248P : Nat := 652057519
def w1248H : Nat := w1248P^395
def w1248N : Nat := 2*w1248H
def w1248Q : Nat := w1248N-1
def w1248U : Nat := 13590*(w1248Q/5000)
private theorem w1248BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1248BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1248BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1248BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1248BasePrime535351 : Nat.Prime 535351 := by norm_num
private theorem w1248BasePrime652057519 : Nat.Prime 652057519 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(7,1),(29,1),(535351,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1248BasePrime2 | exact w1248BasePrime3 | exact w1248BasePrime7 | exact w1248BasePrime29 | exact w1248BasePrime535351
  · decide +kernel
theorem w1248PrimeP : w1248P.Prime := w1248BasePrime652057519
theorem w1248PrimeQ : w1248Q.Prime :=
  companion_pair_pocklington w1248P 395 w1248Q w1248N 3 11568 w1248PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1248Window : intervalExcluded (w1248Q+1) w1248U :=
  prime_power_adjacent_window_both w1248Q 0 w1248P 394 w1248Q w1248U 2 5
    w1248PrimeQ w1248PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1248Complete : intervalExcluded 2 w1248U :=
  intervalExcluded_join _ _ _ _ w1247Complete w1248Window (by decide +kernel)
theorem gap_at_least_three_w1248 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1248U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1248Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1248PrimeQ
#print axioms w1248Window
#print axioms gap_at_least_three_w1248
end Erdos287
