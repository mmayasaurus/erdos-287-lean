module
public import W1192
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1193P : Nat := 41309824234171
def w1193H : Nat := w1193P^255
def w1193N : Nat := 2*w1193H
def w1193Q : Nat := w1193N-1
def w1193U : Nat := 13590*(w1193Q/5000)
private theorem w1193BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1193BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1193BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1193BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1193BasePrime3767 : Nat.Prime 3767 := by norm_num
private theorem w1193BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1193BasePrime75029 : Nat.Prime 75029 := by norm_num
private theorem w1193BasePrime12604873 : Nat.Prime 12604873 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(7,1),(75029,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1193BasePrime2 | exact w1193BasePrime3 | exact w1193BasePrime7 | exact w1193BasePrime75029
  · decide +kernel
private theorem w1193BasePrime41309824234171 : Nat.Prime 41309824234171 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(29,1),(3767,1),(12604873,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1193BasePrime2 | exact w1193BasePrime3 | exact w1193BasePrime5 | exact w1193BasePrime29 | exact w1193BasePrime3767 | exact w1193BasePrime12604873
  · decide +kernel
theorem w1193PrimeP : w1193P.Prime := w1193BasePrime41309824234171
theorem w1193PrimeQ : w1193Q.Prime :=
  companion_pair_pocklington w1193P 255 w1193Q w1193N 6 11537 w1193PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1193Window : intervalExcluded (w1193Q+1) w1193U :=
  prime_power_adjacent_window_both w1193Q 0 w1193P 254 w1193Q w1193U 2 5
    w1193PrimeQ w1193PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1193Complete : intervalExcluded 2 w1193U :=
  intervalExcluded_join _ _ _ _ w1192Complete w1193Window (by decide +kernel)
theorem gap_at_least_three_w1193 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1193U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1193Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1193PrimeQ
#print axioms w1193Window
#print axioms gap_at_least_three_w1193
end Erdos287
