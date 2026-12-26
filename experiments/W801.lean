module
public import W800
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w801P : Nat := 11519069752187
def w801H : Nat := w801P^260
def w801N : Nat := 2*w801H
def w801Q : Nat := w801N-1
def w801U : Nat := 13590*(w801Q/5000)
private theorem w801BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w801BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w801BasePrime402869 : Nat.Prime 402869 := by norm_num
private theorem w801BasePrime138799 : Nat.Prime 138799 := by norm_num
private theorem w801BasePrime11519069752187 : Nat.Prime 11519069752187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(103,1),(402869,1),(138799,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w801BasePrime2 | exact w801BasePrime103 | exact w801BasePrime402869 | exact w801BasePrime138799
  · decide +kernel
theorem w801PrimeP : w801P.Prime := w801BasePrime11519069752187
theorem w801PrimeQ : w801Q.Prime :=
  companion_pair_pocklington w801P 260 w801Q w801N 5 11284 w801PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w801Window : intervalExcluded (w801Q+1) w801U :=
  prime_power_adjacent_window_both w801Q 0 w801P 259 w801Q w801U 2 5
    w801PrimeQ w801PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w801Complete : intervalExcluded 2 w801U :=
  intervalExcluded_join _ _ _ _ w800Complete w801Window (by decide +kernel)
theorem gap_at_least_three_w801 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w801U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w801Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w801PrimeQ
#print axioms w801Window
#print axioms gap_at_least_three_w801
end Erdos287
