module
public import W1754
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1755P : Nat := 26926087
def w1755H : Nat := w1755P^481
def w1755N : Nat := 4*w1755H
def w1755Q : Nat := w1755N+1
def w1755U : Nat := 13590*(w1755N/5000)
private theorem w1755BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1755BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1755BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1755BasePrime407971 : Nat.Prime 407971 := by norm_num
private theorem w1755BasePrime26926087 : Nat.Prime 26926087 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(11,1),(407971,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1755BasePrime2 | exact w1755BasePrime3 | exact w1755BasePrime11 | exact w1755BasePrime407971
  · decide +kernel
theorem w1755PrimeP : w1755P.Prime := w1755BasePrime26926087
theorem w1755PrimeQ : w1755Q.Prime :=
  prime_power_pocklington_fast w1755P 481 w1755Q 2 w1755PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1755Window : intervalExcluded (w1755N+1) w1755U :=
  prime_power_adjacent_window w1755P 480 w1755Q w1755N w1755U 10 2
    w1755PrimeP w1755PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1755Complete : intervalExcluded 2 w1755U :=
  intervalExcluded_join _ _ _ _ w1754Complete w1755Window (by decide +kernel)
theorem gap_at_least_three_w1755 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1755U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1755Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1755PrimeQ
#print axioms w1755Window
#print axioms gap_at_least_three_w1755
end Erdos287
