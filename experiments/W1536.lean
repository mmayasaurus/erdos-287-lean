module
public import W1535
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1536P : Nat := 4215553
def w1536H : Nat := w1536P^533
def w1536N : Nat := 4*w1536H
def w1536Q : Nat := w1536N+1
def w1536U : Nat := 13590*(w1536N/5000)
private theorem w1536BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1536BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1536BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1536BasePrime499 : Nat.Prime 499 := by norm_num
private theorem w1536BasePrime4215553 : Nat.Prime 4215553 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,8),(3,1),(11,1),(499,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1536BasePrime2 | exact w1536BasePrime3 | exact w1536BasePrime11 | exact w1536BasePrime499
  · decide +kernel
theorem w1536PrimeP : w1536P.Prime := w1536BasePrime4215553
theorem w1536PrimeQ : w1536Q.Prime :=
  prime_power_pocklington_fast w1536P 533 w1536Q 2 w1536PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1536Window : intervalExcluded (w1536N+1) w1536U :=
  prime_power_adjacent_window w1536P 532 w1536Q w1536N w1536U 10 2
    w1536PrimeP w1536PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1536Complete : intervalExcluded 2 w1536U :=
  intervalExcluded_join _ _ _ _ w1535Complete w1536Window (by decide +kernel)
theorem gap_at_least_three_w1536 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1536U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1536Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1536PrimeQ
#print axioms w1536Window
#print axioms gap_at_least_three_w1536
end Erdos287
