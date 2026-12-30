module
public import W1338
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1339P : Nat := 65933033624959
def w1339H : Nat := w1339P^253
def w1339N : Nat := 4*w1339H
def w1339Q : Nat := w1339N+1
def w1339U : Nat := 13590*(w1339N/5000)
private theorem w1339BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1339BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1339BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1339BasePrime87649 : Nat.Prime 87649 := by norm_num
private theorem w1339BasePrime505537 : Nat.Prime 505537 := by norm_num
private theorem w1339BasePrime2022149 : Nat.Prime 2022149 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(505537,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1339BasePrime2 | exact w1339BasePrime505537
  · decide +kernel
private theorem w1339BasePrime354478675403 : Nat.Prime 354478675403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(87649,1),(2022149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1339BasePrime2 | exact w1339BasePrime87649 | exact w1339BasePrime2022149
  · decide +kernel
private theorem w1339BasePrime65933033624959 : Nat.Prime 65933033624959 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(31,1),(354478675403,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1339BasePrime2 | exact w1339BasePrime3 | exact w1339BasePrime31 | exact w1339BasePrime354478675403
  · decide +kernel
theorem w1339PrimeP : w1339P.Prime := w1339BasePrime65933033624959
theorem w1339PrimeQ : w1339Q.Prime :=
  prime_power_pocklington_fast w1339P 253 w1339Q 2 w1339PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1339Window : intervalExcluded (w1339N+1) w1339U :=
  prime_power_adjacent_window w1339P 252 w1339Q w1339N w1339U 10 2
    w1339PrimeP w1339PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1339Complete : intervalExcluded 2 w1339U :=
  intervalExcluded_join _ _ _ _ w1338Complete w1339Window (by decide +kernel)
theorem gap_at_least_three_w1339 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1339U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1339Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1339PrimeQ
#print axioms w1339Window
#print axioms gap_at_least_three_w1339
end Erdos287
