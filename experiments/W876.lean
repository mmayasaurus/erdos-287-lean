module
public import W875
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w876P : Nat := 6589207
def w876H : Nat := w876P^500
def w876N : Nat := 6*w876H
def w876Q : Nat := w876N+1
def w876U : Nat := 13590*(w876N/5000)
private theorem w876BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w876BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w876BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w876BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w876BasePrime971 : Nat.Prime 971 := by norm_num
private theorem w876BasePrime6589207 : Nat.Prime 6589207 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,2),(13,1),(29,1),(971,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w876BasePrime2 | exact w876BasePrime3 | exact w876BasePrime13 | exact w876BasePrime29 | exact w876BasePrime971
  · decide +kernel
theorem w876PrimeP : w876P.Prime := w876BasePrime6589207
theorem w876PrimeQ : w876Q.Prime :=
  prime_power_pocklington_fast w876P 500 w876Q 2 w876PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w876Window : intervalExcluded (w876N+1) w876U :=
  prime_power_adjacent_window w876P 499 w876Q w876N w876U 16 2
    w876PrimeP w876PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w876Complete : intervalExcluded 2 w876U :=
  intervalExcluded_join _ _ _ _ w875Complete w876Window (by decide +kernel)
theorem gap_at_least_three_w876 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w876U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w876Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w876PrimeQ
#print axioms w876Window
#print axioms gap_at_least_three_w876
end Erdos287
