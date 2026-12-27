module
public import W918
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w919P : Nat := 17510579
def w919H : Nat := w919P^472
def w919N : Nat := 6*w919H
def w919Q : Nat := w919N+1
def w919U : Nat := 13590*(w919N/5000)
private theorem w919BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w919BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w919BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w919BasePrime2137 : Nat.Prime 2137 := by norm_num
private theorem w919BasePrime17510579 : Nat.Prime 17510579 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(241,1),(2137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w919BasePrime2 | exact w919BasePrime17 | exact w919BasePrime241 | exact w919BasePrime2137
  · decide +kernel
theorem w919PrimeP : w919P.Prime := w919BasePrime17510579
theorem w919PrimeQ : w919Q.Prime :=
  prime_power_pocklington_fast w919P 472 w919Q 2 w919PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w919Window : intervalExcluded (w919N+1) w919U :=
  prime_power_adjacent_window w919P 471 w919Q w919N w919U 16 2
    w919PrimeP w919PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w919Complete : intervalExcluded 2 w919U :=
  intervalExcluded_join _ _ _ _ w918Complete w919Window (by decide +kernel)
theorem gap_at_least_three_w919 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w919U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w919Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w919PrimeQ
#print axioms w919Window
#print axioms gap_at_least_three_w919
end Erdos287
