module
public import W1031
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1032P : Nat := 21538899773
def w1032H : Nat := w1032P^333
def w1032N : Nat := 2*w1032H
def w1032Q : Nat := w1032N+1
def w1032U : Nat := 13590*(w1032N/5000)
private theorem w1032BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1032BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1032BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1032BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1032BasePrime48679 : Nat.Prime 48679 := by norm_num
private theorem w1032BasePrime21538899773 : Nat.Prime 21538899773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(67,1),(127,1),(48679,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1032BasePrime2 | exact w1032BasePrime13 | exact w1032BasePrime67 | exact w1032BasePrime127 | exact w1032BasePrime48679
  · decide +kernel
theorem w1032PrimeP : w1032P.Prime := w1032BasePrime21538899773
theorem w1032PrimeQ : w1032Q.Prime :=
  prime_power_pocklington_fast w1032P 333 w1032Q 2 w1032PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1032Window : intervalExcluded (w1032N+1) w1032U :=
  prime_power_adjacent_window w1032P 332 w1032Q w1032N w1032U 5 2
    w1032PrimeP w1032PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1032Complete : intervalExcluded 2 w1032U :=
  intervalExcluded_join _ _ _ _ w1031Complete w1032Window (by decide +kernel)
theorem gap_at_least_three_w1032 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1032U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1032Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1032PrimeQ
#print axioms w1032Window
#print axioms gap_at_least_three_w1032
end Erdos287
