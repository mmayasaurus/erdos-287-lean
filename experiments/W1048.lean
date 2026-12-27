module
public import W1047
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1048P : Nat := 151157653
def w1048H : Nat := w1048P^421
def w1048N : Nat := 4*w1048H
def w1048Q : Nat := w1048N+1
def w1048U : Nat := 13590*(w1048N/5000)
private theorem w1048BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1048BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1048BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1048BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1048BasePrime3889 : Nat.Prime 3889 := by norm_num
private theorem w1048BasePrime151157653 : Nat.Prime 151157653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(41,1),(79,1),(3889,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1048BasePrime2 | exact w1048BasePrime3 | exact w1048BasePrime41 | exact w1048BasePrime79 | exact w1048BasePrime3889
  · decide +kernel
theorem w1048PrimeP : w1048P.Prime := w1048BasePrime151157653
theorem w1048PrimeQ : w1048Q.Prime :=
  prime_power_pocklington_fast w1048P 421 w1048Q 2 w1048PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1048Window : intervalExcluded (w1048N+1) w1048U :=
  prime_power_adjacent_window w1048P 420 w1048Q w1048N w1048U 10 2
    w1048PrimeP w1048PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1048Complete : intervalExcluded 2 w1048U :=
  intervalExcluded_join _ _ _ _ w1047Complete w1048Window (by decide +kernel)
theorem gap_at_least_three_w1048 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1048U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1048Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1048PrimeQ
#print axioms w1048Window
#print axioms gap_at_least_three_w1048
end Erdos287
