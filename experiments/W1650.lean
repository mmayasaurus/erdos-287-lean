module
public import W1649
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1650P : Nat := 10392210300211
def w1650H : Nat := w1650P^273
def w1650N : Nat := 6*w1650H
def w1650Q : Nat := w1650N+1
def w1650U : Nat := 13590*(w1650N/5000)
private theorem w1650BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1650BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1650BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1650BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w1650BasePrime11731 : Nat.Prime 11731 := by norm_num
private theorem w1650BasePrime170689 : Nat.Prime 170689 := by norm_num
private theorem w1650BasePrime10392210300211 : Nat.Prime 10392210300211 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(173,1),(11731,1),(170689,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1650BasePrime2 | exact w1650BasePrime3 | exact w1650BasePrime5 | exact w1650BasePrime173 | exact w1650BasePrime11731 | exact w1650BasePrime170689
  · decide +kernel
theorem w1650PrimeP : w1650P.Prime := w1650BasePrime10392210300211
theorem w1650PrimeQ : w1650Q.Prime :=
  prime_power_pocklington_fast w1650P 273 w1650Q 2 w1650PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1650Window : intervalExcluded (w1650N+1) w1650U :=
  prime_power_adjacent_window w1650P 272 w1650Q w1650N w1650U 16 2
    w1650PrimeP w1650PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1650Complete : intervalExcluded 2 w1650U :=
  intervalExcluded_join _ _ _ _ w1649Complete w1650Window (by decide +kernel)
theorem gap_at_least_three_w1650 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1650U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1650Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1650PrimeQ
#print axioms w1650Window
#print axioms gap_at_least_three_w1650
end Erdos287
