module
public import W1592
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1593P : Nat := 1015899478189
def w1593H : Nat := w1593P^295
def w1593N : Nat := 10*w1593H
def w1593Q : Nat := w1593N+1
def w1593U : Nat := 13590*(w1593N/5000)
private theorem w1593BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1593BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1593BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1593BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1593BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1593BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1593BasePrime6961 : Nat.Prime 6961 := by norm_num
private theorem w1593BasePrime1727720201 : Nat.Prime 1727720201 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,2),(17,1),(73,1),(6961,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1593BasePrime2 | exact w1593BasePrime5 | exact w1593BasePrime17 | exact w1593BasePrime73 | exact w1593BasePrime6961
  · decide +kernel
private theorem w1593BasePrime1015899478189 : Nat.Prime 1015899478189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,1),(7,2),(1727720201,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1593BasePrime2 | exact w1593BasePrime3 | exact w1593BasePrime7 | exact w1593BasePrime1727720201
  · decide +kernel
theorem w1593PrimeP : w1593P.Prime := w1593BasePrime1015899478189
theorem w1593PrimeQ : w1593Q.Prime :=
  prime_power_pocklington_fast w1593P 295 w1593Q 2 w1593PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1593Window : intervalExcluded (w1593N+1) w1593U :=
  prime_power_adjacent_window w1593P 294 w1593Q w1593N w1593U 27 2
    w1593PrimeP w1593PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1593Complete : intervalExcluded 2 w1593U :=
  intervalExcluded_join _ _ _ _ w1592Complete w1593Window (by decide +kernel)
theorem gap_at_least_three_w1593 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1593U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1593Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1593PrimeQ
#print axioms w1593Window
#print axioms gap_at_least_three_w1593
end Erdos287
