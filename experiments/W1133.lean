module
public import W1132
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1133P : Nat := 47563323921583
def w1133H : Nat := w1133P^253
def w1133N : Nat := 4*w1133H
def w1133Q : Nat := w1133N+1
def w1133U : Nat := 13590*(w1133N/5000)
private theorem w1133BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1133BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1133BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1133BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1133BasePrime811 : Nat.Prime 811 := by norm_num
private theorem w1133BasePrime4987 : Nat.Prime 4987 := by norm_num
private theorem w1133BasePrime14737 : Nat.Prime 14737 := by norm_num
private theorem w1133BasePrime47563323921583 : Nat.Prime 47563323921583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(7,1),(19,1),(811,1),(4987,1),(14737,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1133BasePrime2 | exact w1133BasePrime3 | exact w1133BasePrime7 | exact w1133BasePrime19 | exact w1133BasePrime811 | exact w1133BasePrime4987 | exact w1133BasePrime14737
  · decide +kernel
theorem w1133PrimeP : w1133P.Prime := w1133BasePrime47563323921583
theorem w1133PrimeQ : w1133Q.Prime :=
  prime_power_pocklington_fast w1133P 253 w1133Q 2 w1133PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1133Window : intervalExcluded (w1133N+1) w1133U :=
  prime_power_adjacent_window w1133P 252 w1133Q w1133N w1133U 10 2
    w1133PrimeP w1133PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1133Complete : intervalExcluded 2 w1133U :=
  intervalExcluded_join _ _ _ _ w1132Complete w1133Window (by decide +kernel)
theorem gap_at_least_three_w1133 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1133U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1133Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1133PrimeQ
#print axioms w1133Window
#print axioms gap_at_least_three_w1133
end Erdos287
