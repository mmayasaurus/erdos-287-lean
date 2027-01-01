module
public import W1605
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1606P : Nat := 175672283
def w1606H : Nat := w1606P^430
def w1606N : Nat := 4*w1606H
def w1606Q : Nat := w1606N+1
def w1606U : Nat := 13590*(w1606N/5000)
private theorem w1606BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1606BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1606BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1606BasePrime727 : Nat.Prime 727 := by norm_num
private theorem w1606BasePrime863 : Nat.Prime 863 := by norm_num
private theorem w1606BasePrime87836141 : Nat.Prime 87836141 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(7,1),(727,1),(863,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1606BasePrime2 | exact w1606BasePrime5 | exact w1606BasePrime7 | exact w1606BasePrime727 | exact w1606BasePrime863
  · decide +kernel
private theorem w1606BasePrime175672283 : Nat.Prime 175672283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(87836141,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1606BasePrime2 | exact w1606BasePrime87836141
  · decide +kernel
theorem w1606PrimeP : w1606P.Prime := w1606BasePrime175672283
theorem w1606PrimeQ : w1606Q.Prime :=
  prime_power_pocklington_fast w1606P 430 w1606Q 2 w1606PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1606Window : intervalExcluded (w1606N+1) w1606U :=
  prime_power_adjacent_window w1606P 429 w1606Q w1606N w1606U 10 2
    w1606PrimeP w1606PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1606Complete : intervalExcluded 2 w1606U :=
  intervalExcluded_join _ _ _ _ w1605Complete w1606Window (by decide +kernel)
theorem gap_at_least_three_w1606 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1606U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1606Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1606PrimeQ
#print axioms w1606Window
#print axioms gap_at_least_three_w1606
end Erdos287
