module
public import W1611
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1612P : Nat := 4250179
def w1612H : Nat := w1612P^535
def w1612N : Nat := 4*w1612H
def w1612Q : Nat := w1612N+1
def w1612U : Nat := 13590*(w1612N/5000)
private theorem w1612BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1612BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1612BasePrime78707 : Nat.Prime 78707 := by norm_num
private theorem w1612BasePrime4250179 : Nat.Prime 4250179 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(78707,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1612BasePrime2 | exact w1612BasePrime3 | exact w1612BasePrime78707
  · decide +kernel
theorem w1612PrimeP : w1612P.Prime := w1612BasePrime4250179
theorem w1612PrimeQ : w1612Q.Prime :=
  prime_power_pocklington_fast w1612P 535 w1612Q 2 w1612PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1612Window : intervalExcluded (w1612N+1) w1612U :=
  prime_power_adjacent_window w1612P 534 w1612Q w1612N w1612U 10 2
    w1612PrimeP w1612PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1612Complete : intervalExcluded 2 w1612U :=
  intervalExcluded_join _ _ _ _ w1611Complete w1612Window (by decide +kernel)
theorem gap_at_least_three_w1612 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1612U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1612Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1612PrimeQ
#print axioms w1612Window
#print axioms gap_at_least_three_w1612
end Erdos287
