module
public import W223
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w224P : Nat := 22702181
def w224H : Nat := w224P^447
def w224N : Nat := 2*w224H
def w224Q : Nat := w224N+1
def w224U : Nat := 13590*(w224N/5000)
private theorem w224BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w224BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w224BasePrime709 : Nat.Prime 709 := by norm_num
private theorem w224BasePrime1601 : Nat.Prime 1601 := by norm_num
private theorem w224BasePrime22702181 : Nat.Prime 22702181 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(709,1),(1601,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w224BasePrime2 | exact w224BasePrime5 | exact w224BasePrime709 | exact w224BasePrime1601
  · decide +kernel
theorem w224PrimeP : w224P.Prime := w224BasePrime22702181
theorem w224PrimeQ : w224Q.Prime :=
  prime_power_pocklington_fast w224P 447 w224Q 2 w224PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w224Window : intervalExcluded (w224N+1) w224U :=
  prime_power_adjacent_window w224P 446 w224Q w224N w224U 5 2
    w224PrimeP w224PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w224Complete : intervalExcluded 2 w224U :=
  intervalExcluded_join _ _ _ _ w223Complete w224Window (by decide +kernel)
theorem gap_at_least_three_w224 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w224U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w224Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w224PrimeQ
#print axioms w224Window
#print axioms gap_at_least_three_w224
end Erdos287
