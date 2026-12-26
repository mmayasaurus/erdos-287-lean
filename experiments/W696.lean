module
public import W695
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w696P : Nat := 57961247
def w696H : Nat := w696P^435
def w696N : Nat := 4*w696H
def w696Q : Nat := w696N-1
def w696U : Nat := 13590*(w696Q/5000)
private theorem w696BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w696BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w696BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w696BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w696BasePrime1493 : Nat.Prime 1493 := by norm_num
private theorem w696BasePrime57961247 : Nat.Prime 57961247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(47,1),(59,1),(1493,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w696BasePrime2 | exact w696BasePrime7 | exact w696BasePrime47 | exact w696BasePrime59 | exact w696BasePrime1493
  · decide +kernel
theorem w696PrimeP : w696P.Prime := w696BasePrime57961247
theorem w696PrimeQ : w696Q.Prime :=
  companion_pair_pocklington w696P 435 w696Q w696N 4 11222 w696PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w696Window : intervalExcluded (w696Q+1) w696U :=
  prime_power_adjacent_window_both w696Q 0 w696P 434 w696Q w696U 2 10
    w696PrimeQ w696PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w696Complete : intervalExcluded 2 w696U :=
  intervalExcluded_join _ _ _ _ w695Complete w696Window (by decide +kernel)
theorem gap_at_least_three_w696 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w696U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w696Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w696PrimeQ
#print axioms w696Window
#print axioms gap_at_least_three_w696
end Erdos287
