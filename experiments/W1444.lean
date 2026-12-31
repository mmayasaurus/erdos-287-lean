module
public import W1443
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1444P : Nat := 93531707
def w1444H : Nat := w1444P^441
def w1444N : Nat := 6*w1444H
def w1444Q : Nat := w1444N+1
def w1444U : Nat := 13590*(w1444N/5000)
private theorem w1444BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1444BasePrime359 : Nat.Prime 359 := by norm_num
private theorem w1444BasePrime130267 : Nat.Prime 130267 := by norm_num
private theorem w1444BasePrime93531707 : Nat.Prime 93531707 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(359,1),(130267,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1444BasePrime2 | exact w1444BasePrime359 | exact w1444BasePrime130267
  · decide +kernel
theorem w1444PrimeP : w1444P.Prime := w1444BasePrime93531707
theorem w1444PrimeQ : w1444Q.Prime :=
  prime_power_pocklington_fast w1444P 441 w1444Q 2 w1444PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1444Window : intervalExcluded (w1444N+1) w1444U :=
  prime_power_adjacent_window w1444P 440 w1444Q w1444N w1444U 16 2
    w1444PrimeP w1444PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1444Complete : intervalExcluded 2 w1444U :=
  intervalExcluded_join _ _ _ _ w1443Complete w1444Window (by decide +kernel)
theorem gap_at_least_three_w1444 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1444U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1444Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1444PrimeQ
#print axioms w1444Window
#print axioms gap_at_least_three_w1444
end Erdos287
