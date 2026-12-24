module
public import W337
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w338P : Nat := 5493920933
def w338H : Nat := w338P^340
def w338N : Nat := 8*w338H
def w338Q : Nat := w338N-1
def w338U : Nat := 13590*(w338Q/5000)
private theorem w338BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w338BasePrime337 : Nat.Prime 337 := by norm_num
private theorem w338BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w338BasePrime169817 : Nat.Prime 169817 := by norm_num
private theorem w338BasePrime4075609 : Nat.Prime 4075609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(169817,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w338BasePrime2 | exact w338BasePrime3 | exact w338BasePrime169817
  · decide +kernel
private theorem w338BasePrime5493920933 : Nat.Prime 5493920933 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(337,1),(4075609,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w338BasePrime2 | exact w338BasePrime337 | exact w338BasePrime4075609
  · decide +kernel
theorem w338PrimeP : w338P.Prime := w338BasePrime5493920933
theorem w338PrimeQ : w338Q.Prime :=
  companion_pair_pocklington w338P 340 w338Q w338N 3 11005 w338PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w338Window : intervalExcluded (w338Q+1) w338U :=
  prime_power_adjacent_window_both w338Q 0 w338P 339 w338Q w338U 2 21
    w338PrimeQ w338PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w338Complete : intervalExcluded 2 w338U :=
  intervalExcluded_join _ _ _ _ w337Complete w338Window (by decide +kernel)
theorem gap_at_least_three_w338 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w338U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w338Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w338PrimeQ
#print axioms w338Window
#print axioms gap_at_least_three_w338
end Erdos287
