module
public import W569
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w570P : Nat := 212979128581
def w570H : Nat := w570P^296
def w570N : Nat := 8*w570H
def w570Q : Nat := w570N-1
def w570U : Nat := 13590*(w570Q/5000)
private theorem w570BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w570BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w570BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w570BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w570BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w570BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w570BasePrime14771 : Nat.Prime 14771 := by norm_num
private theorem w570BasePrime1004429 : Nat.Prime 1004429 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(17,1),(14771,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w570BasePrime2 | exact w570BasePrime17 | exact w570BasePrime14771
  · decide +kernel
private theorem w570BasePrime62274599 : Nat.Prime 62274599 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(31,1),(1004429,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w570BasePrime2 | exact w570BasePrime31 | exact w570BasePrime1004429
  · decide +kernel
private theorem w570BasePrime212979128581 : Nat.Prime 212979128581 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5,1),(19,1),(62274599,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w570BasePrime2 | exact w570BasePrime3 | exact w570BasePrime5 | exact w570BasePrime19 | exact w570BasePrime62274599
  · decide +kernel
theorem w570PrimeP : w570P.Prime := w570BasePrime212979128581
theorem w570PrimeQ : w570Q.Prime :=
  companion_pair_pocklington w570P 296 w570Q w570N 3 11144 w570PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w570Window : intervalExcluded (w570Q+1) w570U :=
  prime_power_adjacent_window_both w570Q 0 w570P 295 w570Q w570U 2 21
    w570PrimeQ w570PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w570Complete : intervalExcluded 2 w570U :=
  intervalExcluded_join _ _ _ _ w569Complete w570Window (by decide +kernel)
theorem gap_at_least_three_w570 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w570U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w570Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w570PrimeQ
#print axioms w570Window
#print axioms gap_at_least_three_w570
end Erdos287
