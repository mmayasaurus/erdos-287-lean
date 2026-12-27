module
public import W978
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w979P : Nat := 18563249
def w979H : Nat := w979P^472
def w979N : Nat := 6*w979H
def w979Q : Nat := w979N+1
def w979U : Nat := 13590*(w979N/5000)
private theorem w979BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w979BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w979BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w979BasePrime3637 : Nat.Prime 3637 := by norm_num
private theorem w979BasePrime18563249 : Nat.Prime 18563249 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(11,1),(29,1),(3637,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w979BasePrime2 | exact w979BasePrime11 | exact w979BasePrime29 | exact w979BasePrime3637
  · decide +kernel
theorem w979PrimeP : w979P.Prime := w979BasePrime18563249
theorem w979PrimeQ : w979Q.Prime :=
  prime_power_pocklington_fast w979P 472 w979Q 2 w979PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w979Window : intervalExcluded (w979N+1) w979U :=
  prime_power_adjacent_window w979P 471 w979Q w979N w979U 16 2
    w979PrimeP w979PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w979Complete : intervalExcluded 2 w979U :=
  intervalExcluded_join _ _ _ _ w978Complete w979Window (by decide +kernel)
theorem gap_at_least_three_w979 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w979U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w979Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w979PrimeQ
#print axioms w979Window
#print axioms gap_at_least_three_w979
end Erdos287
