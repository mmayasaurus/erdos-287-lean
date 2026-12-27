module
public import W1084
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1085P : Nat := 575969593
def w1085H : Nat := w1085P^394
def w1085N : Nat := 4*w1085H
def w1085Q : Nat := w1085N+1
def w1085U : Nat := 13590*(w1085N/5000)
private theorem w1085BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1085BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1085BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1085BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w1085BasePrime12611 : Nat.Prime 12611 := by norm_num
private theorem w1085BasePrime575969593 : Nat.Prime 575969593 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,1),(11,1),(173,1),(12611,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1085BasePrime2 | exact w1085BasePrime3 | exact w1085BasePrime11 | exact w1085BasePrime173 | exact w1085BasePrime12611
  · decide +kernel
theorem w1085PrimeP : w1085P.Prime := w1085BasePrime575969593
theorem w1085PrimeQ : w1085Q.Prime :=
  prime_power_pocklington_fast w1085P 394 w1085Q 2 w1085PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1085Window : intervalExcluded (w1085N+1) w1085U :=
  prime_power_adjacent_window w1085P 393 w1085Q w1085N w1085U 10 2
    w1085PrimeP w1085PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1085Complete : intervalExcluded 2 w1085U :=
  intervalExcluded_join _ _ _ _ w1084Complete w1085Window (by decide +kernel)
theorem gap_at_least_three_w1085 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1085U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1085Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1085PrimeQ
#print axioms w1085Window
#print axioms gap_at_least_three_w1085
end Erdos287
