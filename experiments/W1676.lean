module
public import W1675
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1676P : Nat := 30976811
def w1676H : Nat := w1676P^475
def w1676N : Nat := 6*w1676H
def w1676Q : Nat := w1676N+1
def w1676U : Nat := 13590*(w1676N/5000)
private theorem w1676BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1676BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1676BasePrime1301 : Nat.Prime 1301 := by norm_num
private theorem w1676BasePrime2381 : Nat.Prime 2381 := by norm_num
private theorem w1676BasePrime30976811 : Nat.Prime 30976811 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(1301,1),(2381,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1676BasePrime2 | exact w1676BasePrime5 | exact w1676BasePrime1301 | exact w1676BasePrime2381
  · decide +kernel
theorem w1676PrimeP : w1676P.Prime := w1676BasePrime30976811
theorem w1676PrimeQ : w1676Q.Prime :=
  prime_power_pocklington_fast w1676P 475 w1676Q 2 w1676PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1676Window : intervalExcluded (w1676N+1) w1676U :=
  prime_power_adjacent_window w1676P 474 w1676Q w1676N w1676U 16 2
    w1676PrimeP w1676PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1676Complete : intervalExcluded 2 w1676U :=
  intervalExcluded_join _ _ _ _ w1675Complete w1676Window (by decide +kernel)
theorem gap_at_least_three_w1676 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1676U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1676Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1676PrimeQ
#print axioms w1676Window
#print axioms gap_at_least_three_w1676
end Erdos287
