module
public import W1671
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1672P : Nat := 411657451
def w1672H : Nat := w1672P^413
def w1672N : Nat := 6*w1672H
def w1672Q : Nat := w1672N+1
def w1672U : Nat := 13590*(w1672N/5000)
private theorem w1672BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1672BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1672BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1672BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1672BasePrime119321 : Nat.Prime 119321 := by norm_num
private theorem w1672BasePrime411657451 : Nat.Prime 411657451 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,2),(23,1),(119321,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1672BasePrime2 | exact w1672BasePrime3 | exact w1672BasePrime5 | exact w1672BasePrime23 | exact w1672BasePrime119321
  · decide +kernel
theorem w1672PrimeP : w1672P.Prime := w1672BasePrime411657451
theorem w1672PrimeQ : w1672Q.Prime :=
  prime_power_pocklington_fast w1672P 413 w1672Q 2 w1672PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1672Window : intervalExcluded (w1672N+1) w1672U :=
  prime_power_adjacent_window w1672P 412 w1672Q w1672N w1672U 16 2
    w1672PrimeP w1672PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1672Complete : intervalExcluded 2 w1672U :=
  intervalExcluded_join _ _ _ _ w1671Complete w1672Window (by decide +kernel)
theorem gap_at_least_three_w1672 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1672U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1672Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1672PrimeQ
#print axioms w1672Window
#print axioms gap_at_least_three_w1672
end Erdos287
