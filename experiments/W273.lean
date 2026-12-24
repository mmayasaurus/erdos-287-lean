module
public import W272
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w273P : Nat := 411985601
def w273H : Nat := w273P^383
def w273N : Nat := 2*w273H
def w273Q : Nat := w273N+1
def w273U : Nat := 13590*(w273N/5000)
private theorem w273BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w273BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w273BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w273BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w273BasePrime683 : Nat.Prime 683 := by norm_num
private theorem w273BasePrime411985601 : Nat.Prime 411985601 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,6),(5,2),(13,1),(29,1),(683,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w273BasePrime2 | exact w273BasePrime5 | exact w273BasePrime13 | exact w273BasePrime29 | exact w273BasePrime683
  · decide +kernel
theorem w273PrimeP : w273P.Prime := w273BasePrime411985601
theorem w273PrimeQ : w273Q.Prime :=
  prime_power_pocklington_fast w273P 383 w273Q 2 w273PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w273Window : intervalExcluded (w273N+1) w273U :=
  prime_power_adjacent_window w273P 382 w273Q w273N w273U 5 2
    w273PrimeP w273PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w273Complete : intervalExcluded 2 w273U :=
  intervalExcluded_join _ _ _ _ w272Complete w273Window (by decide +kernel)
theorem gap_at_least_three_w273 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w273U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w273Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w273PrimeQ
#print axioms w273Window
#print axioms gap_at_least_three_w273
end Erdos287
