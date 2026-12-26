module
public import W852
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w853P : Nat := 243624310927
def w853H : Nat := w853P^299
def w853N : Nat := 6*w853H
def w853Q : Nat := w853N+1
def w853U : Nat := 13590*(w853N/5000)
private theorem w853BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w853BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w853BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w853BasePrime10427 : Nat.Prime 10427 := by norm_num
private theorem w853BasePrime34159 : Nat.Prime 34159 := by norm_num
private theorem w853BasePrime2137055359 : Nat.Prime 2137055359 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(10427,1),(34159,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w853BasePrime2 | exact w853BasePrime3 | exact w853BasePrime10427 | exact w853BasePrime34159
  · decide +kernel
private theorem w853BasePrime243624310927 : Nat.Prime 243624310927 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,1),(3,1),(19,1),(2137055359,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w853BasePrime2 | exact w853BasePrime3 | exact w853BasePrime19 | exact w853BasePrime2137055359
  · decide +kernel
theorem w853PrimeP : w853P.Prime := w853BasePrime243624310927
theorem w853PrimeQ : w853Q.Prime :=
  prime_power_pocklington_fast w853P 299 w853Q 2 w853PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w853Window : intervalExcluded (w853N+1) w853U :=
  prime_power_adjacent_window w853P 298 w853Q w853N w853U 16 2
    w853PrimeP w853PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w853Complete : intervalExcluded 2 w853U :=
  intervalExcluded_join _ _ _ _ w852Complete w853Window (by decide +kernel)
theorem gap_at_least_three_w853 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w853U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w853Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w853PrimeQ
#print axioms w853Window
#print axioms gap_at_least_three_w853
end Erdos287
