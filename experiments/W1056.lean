module
public import W1055
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1056P : Nat := 2436208927
def w1056H : Nat := w1056P^367
def w1056N : Nat := 6*w1056H
def w1056Q : Nat := w1056N+1
def w1056U : Nat := 13590*(w1056N/5000)
private theorem w1056BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1056BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1056BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1056BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1056BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1056BasePrime2917 : Nat.Prime 2917 := by norm_num
private theorem w1056BasePrime4562189 : Nat.Prime 4562189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(17,1),(23,1),(2917,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1056BasePrime2 | exact w1056BasePrime17 | exact w1056BasePrime23 | exact w1056BasePrime2917
  · decide +kernel
private theorem w1056BasePrime2436208927 : Nat.Prime 2436208927 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(89,1),(4562189,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1056BasePrime2 | exact w1056BasePrime3 | exact w1056BasePrime89 | exact w1056BasePrime4562189
  · decide +kernel
theorem w1056PrimeP : w1056P.Prime := w1056BasePrime2436208927
theorem w1056PrimeQ : w1056Q.Prime :=
  prime_power_pocklington_fast w1056P 367 w1056Q 2 w1056PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1056Window : intervalExcluded (w1056N+1) w1056U :=
  prime_power_adjacent_window w1056P 366 w1056Q w1056N w1056U 16 2
    w1056PrimeP w1056PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1056Complete : intervalExcluded 2 w1056U :=
  intervalExcluded_join _ _ _ _ w1055Complete w1056Window (by decide +kernel)
theorem gap_at_least_three_w1056 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1056U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1056Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1056PrimeQ
#print axioms w1056Window
#print axioms gap_at_least_three_w1056
end Erdos287
