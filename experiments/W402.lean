module
public import W401
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w402P : Nat := 89208247
def w402H : Nat := w402P^418
def w402N : Nat := 4*w402H
def w402Q : Nat := w402N+1
def w402U : Nat := 13590*(w402N/5000)
private theorem w402BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w402BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w402BasePrime2063 : Nat.Prime 2063 := by norm_num
private theorem w402BasePrime7207 : Nat.Prime 7207 := by norm_num
private theorem w402BasePrime89208247 : Nat.Prime 89208247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(2063,1),(7207,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w402BasePrime2 | exact w402BasePrime3 | exact w402BasePrime2063 | exact w402BasePrime7207
  · decide +kernel
theorem w402PrimeP : w402P.Prime := w402BasePrime89208247
theorem w402PrimeQ : w402Q.Prime :=
  prime_power_pocklington_fast w402P 418 w402Q 2 w402PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w402Window : intervalExcluded (w402N+1) w402U :=
  prime_power_adjacent_window w402P 417 w402Q w402N w402U 10 2
    w402PrimeP w402PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w402Complete : intervalExcluded 2 w402U :=
  intervalExcluded_join _ _ _ _ w401Complete w402Window (by decide +kernel)
theorem gap_at_least_three_w402 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w402U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w402Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w402PrimeQ
#print axioms w402Window
#print axioms gap_at_least_three_w402
end Erdos287
