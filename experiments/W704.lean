module
public import W703
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w704P : Nat := 538015993
def w704H : Nat := w704P^387
def w704N : Nat := 2*w704H
def w704Q : Nat := w704N-1
def w704U : Nat := 13590*(w704Q/5000)
private theorem w704BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w704BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w704BasePrime277 : Nat.Prime 277 := by norm_num
private theorem w704BasePrime80929 : Nat.Prime 80929 := by norm_num
private theorem w704BasePrime538015993 : Nat.Prime 538015993 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(277,1),(80929,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w704BasePrime2 | exact w704BasePrime3 | exact w704BasePrime277 | exact w704BasePrime80929
  · decide +kernel
theorem w704PrimeP : w704P.Prime := w704BasePrime538015993
theorem w704PrimeQ : w704Q.Prime :=
  companion_pair_pocklington w704P 387 w704Q w704N 3 11227 w704PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w704Window : intervalExcluded (w704Q+1) w704U :=
  prime_power_adjacent_window_both w704Q 0 w704P 386 w704Q w704U 2 5
    w704PrimeQ w704PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w704Complete : intervalExcluded 2 w704U :=
  intervalExcluded_join _ _ _ _ w703Complete w704Window (by decide +kernel)
theorem gap_at_least_three_w704 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w704U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w704Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w704PrimeQ
#print axioms w704Window
#print axioms gap_at_least_three_w704
end Erdos287
