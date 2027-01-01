module
public import W1639
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1640P : Nat := 378384593
def w1640H : Nat := w1640P^414
def w1640N : Nat := 4*w1640H
def w1640Q : Nat := w1640N+1
def w1640U : Nat := 13590*(w1640N/5000)
private theorem w1640BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1640BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1640BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1640BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w1640BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w1640BasePrime378384593 : Nat.Prime 378384593 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(23,1),(47,1),(131,1),(167,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1640BasePrime2 | exact w1640BasePrime23 | exact w1640BasePrime47 | exact w1640BasePrime131 | exact w1640BasePrime167
  · decide +kernel
theorem w1640PrimeP : w1640P.Prime := w1640BasePrime378384593
theorem w1640PrimeQ : w1640Q.Prime :=
  prime_power_pocklington_fast w1640P 414 w1640Q 2 w1640PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1640Window : intervalExcluded (w1640N+1) w1640U :=
  prime_power_adjacent_window w1640P 413 w1640Q w1640N w1640U 10 2
    w1640PrimeP w1640PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1640Complete : intervalExcluded 2 w1640U :=
  intervalExcluded_join _ _ _ _ w1639Complete w1640Window (by decide +kernel)
theorem gap_at_least_three_w1640 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1640U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1640Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1640PrimeQ
#print axioms w1640Window
#print axioms gap_at_least_three_w1640
end Erdos287
