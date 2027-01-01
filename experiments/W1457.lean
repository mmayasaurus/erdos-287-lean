module
public import W1456
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1457P : Nat := 418277627
def w1457H : Nat := w1457P^408
def w1457N : Nat := 2*w1457H
def w1457Q : Nat := w1457N-1
def w1457U : Nat := 13590*(w1457Q/5000)
private theorem w1457BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1457BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1457BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1457BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1457BasePrime1087 : Nat.Prime 1087 := by norm_num
private theorem w1457BasePrime16087601 : Nat.Prime 16087601 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,2),(37,1),(1087,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1457BasePrime2 | exact w1457BasePrime5 | exact w1457BasePrime37 | exact w1457BasePrime1087
  · decide +kernel
private theorem w1457BasePrime418277627 : Nat.Prime 418277627 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(16087601,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1457BasePrime2 | exact w1457BasePrime13 | exact w1457BasePrime16087601
  · decide +kernel
theorem w1457PrimeP : w1457P.Prime := w1457BasePrime418277627
theorem w1457PrimeQ : w1457Q.Prime :=
  companion_pair_pocklington w1457P 408 w1457Q w1457N 15 11688 w1457PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1457Window : intervalExcluded (w1457Q+1) w1457U :=
  prime_power_adjacent_window_both w1457Q 0 w1457P 407 w1457Q w1457U 2 5
    w1457PrimeQ w1457PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1457Complete : intervalExcluded 2 w1457U :=
  intervalExcluded_join _ _ _ _ w1456Complete w1457Window (by decide +kernel)
theorem gap_at_least_three_w1457 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1457U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1457Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1457PrimeQ
#print axioms w1457Window
#print axioms gap_at_least_three_w1457
end Erdos287
