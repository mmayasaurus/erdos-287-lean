module
public import W462
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w463P : Nat := 1573937
def w463H : Nat := w463P^538
def w463N : Nat := 2*w463H
def w463Q : Nat := w463N-1
def w463U : Nat := 13590*(w463Q/5000)
private theorem w463BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w463BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w463BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w463BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w463BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w463BasePrime1573937 : Nat.Prime 1573937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(7,1),(13,1),(23,1),(47,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w463BasePrime2 | exact w463BasePrime7 | exact w463BasePrime13 | exact w463BasePrime23 | exact w463BasePrime47
  · decide +kernel
theorem w463PrimeP : w463P.Prime := w463BasePrime1573937
theorem w463PrimeQ : w463Q.Prime :=
  companion_pair_pocklington w463P 538 w463Q w463N 3 11078 w463PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w463Window : intervalExcluded (w463Q+1) w463U :=
  prime_power_adjacent_window_both w463Q 0 w463P 537 w463Q w463U 2 5
    w463PrimeQ w463PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w463Complete : intervalExcluded 2 w463U :=
  intervalExcluded_join _ _ _ _ w462Complete w463Window (by decide +kernel)
theorem gap_at_least_three_w463 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w463U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w463Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w463PrimeQ
#print axioms w463Window
#print axioms gap_at_least_three_w463
end Erdos287
