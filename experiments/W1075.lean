module
public import W1074
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1075P : Nat := 225010297
def w1075H : Nat := w1075P^413
def w1075N : Nat := 4*w1075H
def w1075Q : Nat := w1075N+1
def w1075U : Nat := 13590*(w1075N/5000)
private theorem w1075BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1075BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1075BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1075BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1075BasePrime10889 : Nat.Prime 10889 := by norm_num
private theorem w1075BasePrime225010297 : Nat.Prime 225010297 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(7,1),(41,1),(10889,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1075BasePrime2 | exact w1075BasePrime3 | exact w1075BasePrime7 | exact w1075BasePrime41 | exact w1075BasePrime10889
  · decide +kernel
theorem w1075PrimeP : w1075P.Prime := w1075BasePrime225010297
theorem w1075PrimeQ : w1075Q.Prime :=
  prime_power_pocklington_fast w1075P 413 w1075Q 2 w1075PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1075Window : intervalExcluded (w1075N+1) w1075U :=
  prime_power_adjacent_window w1075P 412 w1075Q w1075N w1075U 10 2
    w1075PrimeP w1075PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1075Complete : intervalExcluded 2 w1075U :=
  intervalExcluded_join _ _ _ _ w1074Complete w1075Window (by decide +kernel)
theorem gap_at_least_three_w1075 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1075U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1075Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1075PrimeQ
#print axioms w1075Window
#print axioms gap_at_least_three_w1075
end Erdos287
