module
public import W1672
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1673P : Nat := 12225761
def w1673H : Nat := w1673P^502
def w1673N : Nat := 6*w1673H
def w1673Q : Nat := w1673N+1
def w1673U : Nat := 13590*(w1673N/5000)
private theorem w1673BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1673BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1673BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1673BasePrime1777 : Nat.Prime 1777 := by norm_num
private theorem w1673BasePrime12225761 : Nat.Prime 12225761 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,5),(5,1),(43,1),(1777,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1673BasePrime2 | exact w1673BasePrime5 | exact w1673BasePrime43 | exact w1673BasePrime1777
  · decide +kernel
theorem w1673PrimeP : w1673P.Prime := w1673BasePrime12225761
theorem w1673PrimeQ : w1673Q.Prime :=
  prime_power_pocklington_fast w1673P 502 w1673Q 2 w1673PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1673Window : intervalExcluded (w1673N+1) w1673U :=
  prime_power_adjacent_window w1673P 501 w1673Q w1673N w1673U 16 2
    w1673PrimeP w1673PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1673Complete : intervalExcluded 2 w1673U :=
  intervalExcluded_join _ _ _ _ w1672Complete w1673Window (by decide +kernel)
theorem gap_at_least_three_w1673 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1673U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1673Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1673PrimeQ
#print axioms w1673Window
#print axioms gap_at_least_three_w1673
end Erdos287
