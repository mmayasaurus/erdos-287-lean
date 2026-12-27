module
public import W1107
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1108P : Nat := 12421261
def w1108H : Nat := w1108P^487
def w1108N : Nat := 6*w1108H
def w1108Q : Nat := w1108N+1
def w1108U : Nat := 13590*(w1108N/5000)
private theorem w1108BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1108BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1108BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1108BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w1108BasePrime457 : Nat.Prime 457 := by norm_num
private theorem w1108BasePrime12421261 : Nat.Prime 12421261 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(3,2),(5,1),(151,1),(457,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1108BasePrime2 | exact w1108BasePrime3 | exact w1108BasePrime5 | exact w1108BasePrime151 | exact w1108BasePrime457
  · decide +kernel
theorem w1108PrimeP : w1108P.Prime := w1108BasePrime12421261
theorem w1108PrimeQ : w1108Q.Prime :=
  prime_power_pocklington_fast w1108P 487 w1108Q 2 w1108PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1108Window : intervalExcluded (w1108N+1) w1108U :=
  prime_power_adjacent_window w1108P 486 w1108Q w1108N w1108U 16 2
    w1108PrimeP w1108PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1108Complete : intervalExcluded 2 w1108U :=
  intervalExcluded_join _ _ _ _ w1107Complete w1108Window (by decide +kernel)
theorem gap_at_least_three_w1108 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1108U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1108Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1108PrimeQ
#print axioms w1108Window
#print axioms gap_at_least_three_w1108
end Erdos287
