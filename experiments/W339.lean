module
public import W338
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w339P : Nat := 26009935057
def w339H : Nat := w339P^318
def w339N : Nat := 4*w339H
def w339Q : Nat := w339N+1
def w339U : Nat := 13590*(w339N/5000)
private theorem w339BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w339BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w339BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w339BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w339BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w339BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w339BasePrime8601169 : Nat.Prime 8601169 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,4),(3,1),(29,1),(37,1),(167,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w339BasePrime2 | exact w339BasePrime3 | exact w339BasePrime29 | exact w339BasePrime37 | exact w339BasePrime167
  · decide +kernel
private theorem w339BasePrime26009935057 : Nat.Prime 26009935057 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,3),(7,1),(8601169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w339BasePrime2 | exact w339BasePrime3 | exact w339BasePrime7 | exact w339BasePrime8601169
  · decide +kernel
theorem w339PrimeP : w339P.Prime := w339BasePrime26009935057
theorem w339PrimeQ : w339Q.Prime :=
  prime_power_pocklington_fast w339P 318 w339Q 2 w339PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w339Window : intervalExcluded (w339N+1) w339U :=
  prime_power_adjacent_window w339P 317 w339Q w339N w339U 10 2
    w339PrimeP w339PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w339Complete : intervalExcluded 2 w339U :=
  intervalExcluded_join _ _ _ _ w338Complete w339Window (by decide +kernel)
theorem gap_at_least_three_w339 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w339U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w339Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w339PrimeQ
#print axioms w339Window
#print axioms gap_at_least_three_w339
end Erdos287
