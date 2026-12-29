module
public import W1243
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1244P : Nat := 44674592740247
def w1244H : Nat := w1244P^255
def w1244N : Nat := 2*w1244H
def w1244Q : Nat := w1244N+1
def w1244U : Nat := 13590*(w1244N/5000)
private theorem w1244BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1244BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1244BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1244BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w1244BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w1244BasePrime653 : Nat.Prime 653 := by norm_num
private theorem w1244BasePrime44674592740247 : Nat.Prime 44674592740247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,2),(23,3),(181,1),(317,1),(653,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1244BasePrime2 | exact w1244BasePrime7 | exact w1244BasePrime23 | exact w1244BasePrime181 | exact w1244BasePrime317 | exact w1244BasePrime653
  · decide +kernel
theorem w1244PrimeP : w1244P.Prime := w1244BasePrime44674592740247
theorem w1244PrimeQ : w1244Q.Prime :=
  prime_power_pocklington_fast w1244P 255 w1244Q 2 w1244PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1244Window : intervalExcluded (w1244N+1) w1244U :=
  prime_power_adjacent_window w1244P 254 w1244Q w1244N w1244U 5 2
    w1244PrimeP w1244PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1244Complete : intervalExcluded 2 w1244U :=
  intervalExcluded_join _ _ _ _ w1243Complete w1244Window (by decide +kernel)
theorem gap_at_least_three_w1244 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1244U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1244Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1244PrimeQ
#print axioms w1244Window
#print axioms gap_at_least_three_w1244
end Erdos287
