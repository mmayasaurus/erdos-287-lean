module
public import W933
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w934P : Nat := 13934891
def w934H : Nat := w934P^479
def w934N : Nat := 4*w934H
def w934Q : Nat := w934N-1
def w934U : Nat := 13590*(w934Q/5000)
private theorem w934BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w934BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w934BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w934BasePrime9677 : Nat.Prime 9677 := by norm_num
private theorem w934BasePrime1393489 : Nat.Prime 1393489 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,2),(9677,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w934BasePrime2 | exact w934BasePrime3 | exact w934BasePrime9677
  · decide +kernel
private theorem w934BasePrime13934891 : Nat.Prime 13934891 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(1393489,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w934BasePrime2 | exact w934BasePrime5 | exact w934BasePrime1393489
  · decide +kernel
theorem w934PrimeP : w934P.Prime := w934BasePrime13934891
theorem w934PrimeQ : w934Q.Prime :=
  companion_pair_pocklington w934P 479 w934Q w934N 3 11371 w934PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w934Window : intervalExcluded (w934Q+1) w934U :=
  prime_power_adjacent_window_both w934Q 0 w934P 478 w934Q w934U 2 10
    w934PrimeQ w934PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w934Complete : intervalExcluded 2 w934U :=
  intervalExcluded_join _ _ _ _ w933Complete w934Window (by decide +kernel)
theorem gap_at_least_three_w934 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w934U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w934Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w934PrimeQ
#print axioms w934Window
#print axioms gap_at_least_three_w934
end Erdos287
