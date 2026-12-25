module
public import W376
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w377P : Nat := 28776599
def w377H : Nat := w377P^445
def w377N : Nat := 6*w377H
def w377Q : Nat := w377N-1
def w377U : Nat := 13590*(w377Q/5000)
private theorem w377BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w377BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w377BasePrime229 : Nat.Prime 229 := by norm_num
private theorem w377BasePrime757 : Nat.Prime 757 := by norm_num
private theorem w377BasePrime28776599 : Nat.Prime 28776599 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(83,1),(229,1),(757,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w377BasePrime2 | exact w377BasePrime83 | exact w377BasePrime229 | exact w377BasePrime757
  · decide +kernel
theorem w377PrimeP : w377P.Prime := w377BasePrime28776599
theorem w377PrimeQ : w377Q.Prime :=
  companion_pair_pocklington w377P 445 w377Q w377N 3 11030 w377PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w377Window : intervalExcluded (w377Q+1) w377U :=
  prime_power_adjacent_window_both w377Q 0 w377P 444 w377Q w377U 2 16
    w377PrimeQ w377PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w377Complete : intervalExcluded 2 w377U :=
  intervalExcluded_join _ _ _ _ w376Complete w377Window (by decide +kernel)
theorem gap_at_least_three_w377 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w377U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w377Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w377PrimeQ
#print axioms w377Window
#print axioms gap_at_least_three_w377
end Erdos287
