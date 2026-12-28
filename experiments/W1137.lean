module
public import W1136
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1137P : Nat := 3919247
def w1137H : Nat := w1137P^525
def w1137N : Nat := 6*w1137H
def w1137Q : Nat := w1137N+1
def w1137U : Nat := 13590*(w1137N/5000)
private theorem w1137BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1137BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1137BasePrime85201 : Nat.Prime 85201 := by norm_num
private theorem w1137BasePrime3919247 : Nat.Prime 3919247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(23,1),(85201,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1137BasePrime2 | exact w1137BasePrime23 | exact w1137BasePrime85201
  · decide +kernel
theorem w1137PrimeP : w1137P.Prime := w1137BasePrime3919247
theorem w1137PrimeQ : w1137Q.Prime :=
  prime_power_pocklington_fast w1137P 525 w1137Q 2 w1137PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1137Window : intervalExcluded (w1137N+1) w1137U :=
  prime_power_adjacent_window w1137P 524 w1137Q w1137N w1137U 16 2
    w1137PrimeP w1137PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1137Complete : intervalExcluded 2 w1137U :=
  intervalExcluded_join _ _ _ _ w1136Complete w1137Window (by decide +kernel)
theorem gap_at_least_three_w1137 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1137U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1137Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1137PrimeQ
#print axioms w1137Window
#print axioms gap_at_least_three_w1137
end Erdos287
