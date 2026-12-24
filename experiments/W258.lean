module
public import W257
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w258P : Nat := 1818495323
def w258H : Nat := w258P^356
def w258N : Nat := 2*w258H
def w258Q : Nat := w258N-1
def w258U : Nat := 13590*(w258Q/5000)
private theorem w258BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w258BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w258BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w258BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w258BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w258BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w258BasePrime5647501 : Nat.Prime 5647501 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,2),(5,4),(251,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w258BasePrime2 | exact w258BasePrime3 | exact w258BasePrime5 | exact w258BasePrime251
  · decide +kernel
private theorem w258BasePrime1818495323 : Nat.Prime 1818495323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(23,1),(5647501,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w258BasePrime2 | exact w258BasePrime7 | exact w258BasePrime23 | exact w258BasePrime5647501
  · decide +kernel
theorem w258PrimeP : w258P.Prime := w258BasePrime1818495323
theorem w258PrimeQ : w258Q.Prime :=
  companion_pair_pocklington w258P 356 w258Q w258N 9 10953 w258PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w258Window : intervalExcluded (w258Q+1) w258U :=
  prime_power_adjacent_window_both w258Q 0 w258P 355 w258Q w258U 2 5
    w258PrimeQ w258PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w258Complete : intervalExcluded 2 w258U :=
  intervalExcluded_join _ _ _ _ w257Complete w258Window (by decide +kernel)
theorem gap_at_least_three_w258 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w258U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w258Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w258PrimeQ
#print axioms w258Window
#print axioms gap_at_least_three_w258
end Erdos287
