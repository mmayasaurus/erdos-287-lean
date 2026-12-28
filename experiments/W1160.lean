module
public import W1159
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1160P : Nat := 4896013
def w1160H : Nat := w1160P^518
def w1160N : Nat := 4*w1160H
def w1160Q : Nat := w1160N+1
def w1160U : Nat := 13590*(w1160N/5000)
private theorem w1160BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1160BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1160BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1160BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1160BasePrime1279 : Nat.Prime 1279 := by norm_num
private theorem w1160BasePrime4896013 : Nat.Prime 4896013 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(29,1),(1279,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1160BasePrime2 | exact w1160BasePrime3 | exact w1160BasePrime11 | exact w1160BasePrime29 | exact w1160BasePrime1279
  · decide +kernel
theorem w1160PrimeP : w1160P.Prime := w1160BasePrime4896013
theorem w1160PrimeQ : w1160Q.Prime :=
  prime_power_pocklington_fast w1160P 518 w1160Q 2 w1160PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1160Window : intervalExcluded (w1160N+1) w1160U :=
  prime_power_adjacent_window w1160P 517 w1160Q w1160N w1160U 10 2
    w1160PrimeP w1160PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1160Complete : intervalExcluded 2 w1160U :=
  intervalExcluded_join _ _ _ _ w1159Complete w1160Window (by decide +kernel)
theorem gap_at_least_three_w1160 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1160U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1160Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1160PrimeQ
#print axioms w1160Window
#print axioms gap_at_least_three_w1160
end Erdos287
