module
public import W803
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w804P : Nat := 4170017
def w804H : Nat := w804P^513
def w804N : Nat := 4*w804H
def w804Q : Nat := w804N-1
def w804U : Nat := 13590*(w804Q/5000)
private theorem w804BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w804BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w804BasePrime863 : Nat.Prime 863 := by norm_num
private theorem w804BasePrime4170017 : Nat.Prime 4170017 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(151,1),(863,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w804BasePrime2 | exact w804BasePrime151 | exact w804BasePrime863
  · decide +kernel
theorem w804PrimeP : w804P.Prime := w804BasePrime4170017
theorem w804PrimeQ : w804Q.Prime :=
  companion_pair_pocklington w804P 513 w804Q w804N 3 11285 w804PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w804Window : intervalExcluded (w804Q+1) w804U :=
  prime_power_adjacent_window_both w804Q 0 w804P 512 w804Q w804U 2 10
    w804PrimeQ w804PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w804Complete : intervalExcluded 2 w804U :=
  intervalExcluded_join _ _ _ _ w803Complete w804Window (by decide +kernel)
theorem gap_at_least_three_w804 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w804U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w804Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w804PrimeQ
#print axioms w804Window
#print axioms gap_at_least_three_w804
end Erdos287
