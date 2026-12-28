module
public import W1149
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1150P : Nat := 661788743071
def w1150H : Nat := w1150P^293
def w1150N : Nat := 10*w1150H
def w1150Q : Nat := w1150N+1
def w1150U : Nat := 13590*(w1150N/5000)
private theorem w1150BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1150BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1150BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1150BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1150BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1150BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1150BasePrime651649 : Nat.Prime 651649 := by norm_num
private theorem w1150BasePrime7819789 : Nat.Prime 7819789 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(651649,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1150BasePrime2 | exact w1150BasePrime3 | exact w1150BasePrime651649
  · decide +kernel
private theorem w1150BasePrime661788743071 : Nat.Prime 661788743071 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(7,1),(13,1),(31,1),(7819789,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1150BasePrime2 | exact w1150BasePrime3 | exact w1150BasePrime5 | exact w1150BasePrime7 | exact w1150BasePrime13 | exact w1150BasePrime31 | exact w1150BasePrime7819789
  · decide +kernel
theorem w1150PrimeP : w1150P.Prime := w1150BasePrime661788743071
theorem w1150PrimeQ : w1150Q.Prime :=
  prime_power_pocklington_fast w1150P 293 w1150Q 2 w1150PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1150Window : intervalExcluded (w1150N+1) w1150U :=
  prime_power_adjacent_window w1150P 292 w1150Q w1150N w1150U 27 2
    w1150PrimeP w1150PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1150Complete : intervalExcluded 2 w1150U :=
  intervalExcluded_join _ _ _ _ w1149Complete w1150Window (by decide +kernel)
theorem gap_at_least_three_w1150 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1150U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1150Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1150PrimeQ
#print axioms w1150Window
#print axioms gap_at_least_three_w1150
end Erdos287
