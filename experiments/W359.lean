module
public import W358
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w359P : Nat := 505279163
def w359H : Nat := w359P^381
def w359N : Nat := 4*w359H
def w359Q : Nat := w359N-1
def w359U : Nat := 13590*(w359Q/5000)
private theorem w359BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w359BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w359BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w359BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w359BasePrime11411 : Nat.Prime 11411 := by norm_num
private theorem w359BasePrime6161941 : Nat.Prime 6161941 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(5,1),(11411,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w359BasePrime2 | exact w359BasePrime3 | exact w359BasePrime5 | exact w359BasePrime11411
  · decide +kernel
private theorem w359BasePrime505279163 : Nat.Prime 505279163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(41,1),(6161941,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w359BasePrime2 | exact w359BasePrime41 | exact w359BasePrime6161941
  · decide +kernel
theorem w359PrimeP : w359P.Prime := w359BasePrime505279163
theorem w359PrimeQ : w359Q.Prime :=
  companion_pair_pocklington w359P 381 w359Q w359N 4 11019 w359PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w359Window : intervalExcluded (w359Q+1) w359U :=
  prime_power_adjacent_window_both w359Q 0 w359P 380 w359Q w359U 2 10
    w359PrimeQ w359PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w359Complete : intervalExcluded 2 w359U :=
  intervalExcluded_join _ _ _ _ w358Complete w359Window (by decide +kernel)
theorem gap_at_least_three_w359 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w359U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w359Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w359PrimeQ
#print axioms w359Window
#print axioms gap_at_least_three_w359
end Erdos287
