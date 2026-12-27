module
public import W949
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w950P : Nat := 184241139323
def w950H : Nat := w950P^304
def w950N : Nat := 6*w950H
def w950Q : Nat := w950N+1
def w950U : Nat := 13590*(w950N/5000)
private theorem w950BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w950BasePrime386219 : Nat.Prime 386219 := by norm_num
private theorem w950BasePrime238519 : Nat.Prime 238519 := by norm_num
private theorem w950BasePrime184241139323 : Nat.Prime 184241139323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(386219,1),(238519,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w950BasePrime2 | exact w950BasePrime386219 | exact w950BasePrime238519
  · decide +kernel
theorem w950PrimeP : w950P.Prime := w950BasePrime184241139323
theorem w950PrimeQ : w950Q.Prime :=
  prime_power_pocklington_fast w950P 304 w950Q 2 w950PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w950Window : intervalExcluded (w950N+1) w950U :=
  prime_power_adjacent_window w950P 303 w950Q w950N w950U 16 2
    w950PrimeP w950PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w950Complete : intervalExcluded 2 w950U :=
  intervalExcluded_join _ _ _ _ w949Complete w950Window (by decide +kernel)
theorem gap_at_least_three_w950 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w950U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w950Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w950PrimeQ
#print axioms w950Window
#print axioms gap_at_least_three_w950
end Erdos287
