module
public import W859
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w860P : Nat := 5738336629
def w860H : Nat := w860P^349
def w860N : Nat := 8*w860H
def w860Q : Nat := w860N-1
def w860U : Nat := 13590*(w860Q/5000)
private theorem w860BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w860BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w860BasePrime5011 : Nat.Prime 5011 := by norm_num
private theorem w860BasePrime95429 : Nat.Prime 95429 := by norm_num
private theorem w860BasePrime5738336629 : Nat.Prime 5738336629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5011,1),(95429,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w860BasePrime2 | exact w860BasePrime3 | exact w860BasePrime5011 | exact w860BasePrime95429
  · decide +kernel
theorem w860PrimeP : w860P.Prime := w860BasePrime5738336629
theorem w860PrimeQ : w860Q.Prime :=
  companion_pair_pocklington w860P 349 w860Q w860N 4 11318 w860PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w860Window : intervalExcluded (w860Q+1) w860U :=
  prime_power_adjacent_window_both w860Q 0 w860P 348 w860Q w860U 2 21
    w860PrimeQ w860PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w860Complete : intervalExcluded 2 w860U :=
  intervalExcluded_join _ _ _ _ w859Complete w860Window (by decide +kernel)
theorem gap_at_least_three_w860 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w860U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w860Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w860PrimeQ
#print axioms w860Window
#print axioms gap_at_least_three_w860
end Erdos287
