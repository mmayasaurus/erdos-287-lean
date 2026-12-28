module
public import W1171
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1172P : Nat := 126783817
def w1172H : Nat := w1172P^428
def w1172N : Nat := 2*w1172H
def w1172Q : Nat := w1172N-1
def w1172U : Nat := 13590*(w1172Q/5000)
private theorem w1172BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1172BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1172BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1172BasePrime112397 : Nat.Prime 112397 := by norm_num
private theorem w1172BasePrime126783817 : Nat.Prime 126783817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(47,1),(112397,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1172BasePrime2 | exact w1172BasePrime3 | exact w1172BasePrime47 | exact w1172BasePrime112397
  · decide +kernel
theorem w1172PrimeP : w1172P.Prime := w1172BasePrime126783817
theorem w1172PrimeQ : w1172Q.Prime :=
  companion_pair_pocklington w1172P 428 w1172Q w1172N 9 11523 w1172PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1172Window : intervalExcluded (w1172Q+1) w1172U :=
  prime_power_adjacent_window_both w1172Q 0 w1172P 427 w1172Q w1172U 2 5
    w1172PrimeQ w1172PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1172Complete : intervalExcluded 2 w1172U :=
  intervalExcluded_join _ _ _ _ w1171Complete w1172Window (by decide +kernel)
theorem gap_at_least_three_w1172 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1172U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1172Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1172PrimeQ
#print axioms w1172Window
#print axioms gap_at_least_three_w1172
end Erdos287
