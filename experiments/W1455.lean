module
public import W1454
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1455P : Nat := 652616347
def w1455H : Nat := w1455P^399
def w1455N : Nat := 4*w1455H
def w1455Q : Nat := w1455N+1
def w1455U : Nat := 13590*(w1455N/5000)
private theorem w1455BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1455BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1455BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1455BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1455BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1455BasePrime1291 : Nat.Prime 1291 := by norm_num
private theorem w1455BasePrime1843549 : Nat.Prime 1843549 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(7,1),(17,1),(1291,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1455BasePrime2 | exact w1455BasePrime3 | exact w1455BasePrime7 | exact w1455BasePrime17 | exact w1455BasePrime1291
  · decide +kernel
private theorem w1455BasePrime652616347 : Nat.Prime 652616347 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,1),(59,1),(1843549,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1455BasePrime2 | exact w1455BasePrime3 | exact w1455BasePrime59 | exact w1455BasePrime1843549
  · decide +kernel
theorem w1455PrimeP : w1455P.Prime := w1455BasePrime652616347
theorem w1455PrimeQ : w1455Q.Prime :=
  prime_power_pocklington_fast w1455P 399 w1455Q 2 w1455PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1455Window : intervalExcluded (w1455N+1) w1455U :=
  prime_power_adjacent_window w1455P 398 w1455Q w1455N w1455U 10 2
    w1455PrimeP w1455PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1455Complete : intervalExcluded 2 w1455U :=
  intervalExcluded_join _ _ _ _ w1454Complete w1455Window (by decide +kernel)
theorem gap_at_least_three_w1455 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1455U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1455Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1455PrimeQ
#print axioms w1455Window
#print axioms gap_at_least_three_w1455
end Erdos287
