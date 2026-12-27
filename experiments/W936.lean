module
public import W935
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w936P : Nat := 161344639
def w936H : Nat := w936P^417
def w936N : Nat := 2*w936H
def w936Q : Nat := w936N-1
def w936U : Nat := 13590*(w936Q/5000)
private theorem w936BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w936BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w936BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w936BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w936BasePrime7577 : Nat.Prime 7577 := by norm_num
private theorem w936BasePrime161344639 : Nat.Prime 161344639 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,1),(3,2),(7,1),(13,2),(7577,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w936BasePrime2 | exact w936BasePrime3 | exact w936BasePrime7 | exact w936BasePrime13 | exact w936BasePrime7577
  · decide +kernel
theorem w936PrimeP : w936P.Prime := w936BasePrime161344639
theorem w936PrimeQ : w936Q.Prime :=
  companion_pair_pocklington w936P 417 w936Q w936N 3 11372 w936PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w936Window : intervalExcluded (w936Q+1) w936U :=
  prime_power_adjacent_window_both w936Q 0 w936P 416 w936Q w936U 2 5
    w936PrimeQ w936PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w936Complete : intervalExcluded 2 w936U :=
  intervalExcluded_join _ _ _ _ w935Complete w936Window (by decide +kernel)
theorem gap_at_least_three_w936 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w936U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w936Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w936PrimeQ
#print axioms w936Window
#print axioms gap_at_least_three_w936
end Erdos287
