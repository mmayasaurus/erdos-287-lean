module
public import W1578
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1579P : Nat := 4770427
def w1579H : Nat := w1579P^530
def w1579N : Nat := 4*w1579H
def w1579Q : Nat := w1579N+1
def w1579U : Nat := 13590*(w1579N/5000)
private theorem w1579BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1579BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1579BasePrime795071 : Nat.Prime 795071 := by norm_num
private theorem w1579BasePrime4770427 : Nat.Prime 4770427 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(795071,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1579BasePrime2 | exact w1579BasePrime3 | exact w1579BasePrime795071
  · decide +kernel
theorem w1579PrimeP : w1579P.Prime := w1579BasePrime4770427
theorem w1579PrimeQ : w1579Q.Prime :=
  prime_power_pocklington_fast w1579P 530 w1579Q 2 w1579PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1579Window : intervalExcluded (w1579N+1) w1579U :=
  prime_power_adjacent_window w1579P 529 w1579Q w1579N w1579U 10 2
    w1579PrimeP w1579PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1579Complete : intervalExcluded 2 w1579U :=
  intervalExcluded_join _ _ _ _ w1578Complete w1579Window (by decide +kernel)
theorem gap_at_least_three_w1579 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1579U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1579Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1579PrimeQ
#print axioms w1579Window
#print axioms gap_at_least_three_w1579
end Erdos287
