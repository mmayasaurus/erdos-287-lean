module
public import W643
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w644P : Nat := 155521007
def w644H : Nat := w644P^411
def w644N : Nat := 6*w644H
def w644Q : Nat := w644N+1
def w644U : Nat := 13590*(w644N/5000)
private theorem w644BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w644BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w644BasePrime761 : Nat.Prime 761 := by norm_num
private theorem w644BasePrime2689 : Nat.Prime 2689 := by norm_num
private theorem w644BasePrime77760503 : Nat.Prime 77760503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(19,1),(761,1),(2689,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w644BasePrime2 | exact w644BasePrime19 | exact w644BasePrime761 | exact w644BasePrime2689
  · decide +kernel
private theorem w644BasePrime155521007 : Nat.Prime 155521007 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(77760503,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w644BasePrime2 | exact w644BasePrime77760503
  · decide +kernel
theorem w644PrimeP : w644P.Prime := w644BasePrime155521007
theorem w644PrimeQ : w644Q.Prime :=
  prime_power_pocklington_fast w644P 411 w644Q 2 w644PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w644Window : intervalExcluded (w644N+1) w644U :=
  prime_power_adjacent_window w644P 410 w644Q w644N w644U 16 2
    w644PrimeP w644PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w644Complete : intervalExcluded 2 w644U :=
  intervalExcluded_join _ _ _ _ w643Complete w644Window (by decide +kernel)
theorem gap_at_least_three_w644 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w644U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w644Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w644PrimeQ
#print axioms w644Window
#print axioms gap_at_least_three_w644
end Erdos287
