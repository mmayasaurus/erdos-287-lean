module
public import W1292
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1293P : Nat := 10791191
def w1293H : Nat := w1293P^496
def w1293N : Nat := 2*w1293H
def w1293Q : Nat := w1293N-1
def w1293U : Nat := 13590*(w1293Q/5000)
private theorem w1293BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1293BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1293BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1293BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1293BasePrime293 : Nat.Prime 293 := by norm_num
private theorem w1293BasePrime10791191 : Nat.Prime 10791191 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(29,1),(127,1),(293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1293BasePrime2 | exact w1293BasePrime5 | exact w1293BasePrime29 | exact w1293BasePrime127 | exact w1293BasePrime293
  · decide +kernel
theorem w1293PrimeP : w1293P.Prime := w1293BasePrime10791191
theorem w1293PrimeQ : w1293Q.Prime :=
  companion_pair_pocklington w1293P 496 w1293Q w1293N 5 11591 w1293PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1293Window : intervalExcluded (w1293Q+1) w1293U :=
  prime_power_adjacent_window_both w1293Q 0 w1293P 495 w1293Q w1293U 2 5
    w1293PrimeQ w1293PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1293Complete : intervalExcluded 2 w1293U :=
  intervalExcluded_join _ _ _ _ w1292Complete w1293Window (by decide +kernel)
theorem gap_at_least_three_w1293 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1293U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1293Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1293PrimeQ
#print axioms w1293Window
#print axioms gap_at_least_three_w1293
end Erdos287
