module
public import W319
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w320P : Nat := 27147803
def w320H : Nat := w320P^445
def w320N : Nat := 4*w320H
def w320Q : Nat := w320N-1
def w320U : Nat := 13590*(w320Q/5000)
private theorem w320BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w320BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w320BasePrime112181 : Nat.Prime 112181 := by norm_num
private theorem w320BasePrime27147803 : Nat.Prime 27147803 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,2),(112181,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w320BasePrime2 | exact w320BasePrime11 | exact w320BasePrime112181
  · decide +kernel
theorem w320PrimeP : w320P.Prime := w320BasePrime27147803
theorem w320PrimeQ : w320Q.Prime :=
  companion_pair_pocklington w320P 445 w320Q w320N 4 10992 w320PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w320Window : intervalExcluded (w320Q+1) w320U :=
  prime_power_adjacent_window_both w320Q 0 w320P 444 w320Q w320U 2 10
    w320PrimeQ w320PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w320Complete : intervalExcluded 2 w320U :=
  intervalExcluded_join _ _ _ _ w319Complete w320Window (by decide +kernel)
theorem gap_at_least_three_w320 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w320U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w320Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w320PrimeQ
#print axioms w320Window
#print axioms gap_at_least_three_w320
end Erdos287
