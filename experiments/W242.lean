module
public import W241
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w242P : Nat := 34218967
def w242H : Nat := w242P^437
def w242N : Nat := 4*w242H
def w242Q : Nat := w242N+1
def w242U : Nat := 13590*(w242N/5000)
private theorem w242BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w242BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w242BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w242BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w242BasePrime8387 : Nat.Prime 8387 := by norm_num
private theorem w242BasePrime5703161 : Nat.Prime 5703161 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(17,1),(8387,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w242BasePrime2 | exact w242BasePrime5 | exact w242BasePrime17 | exact w242BasePrime8387
  · decide +kernel
private theorem w242BasePrime34218967 : Nat.Prime 34218967 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5703161,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w242BasePrime2 | exact w242BasePrime3 | exact w242BasePrime5703161
  · decide +kernel
theorem w242PrimeP : w242P.Prime := w242BasePrime34218967
theorem w242PrimeQ : w242Q.Prime :=
  prime_power_pocklington_fast w242P 437 w242Q 2 w242PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w242Window : intervalExcluded (w242N+1) w242U :=
  prime_power_adjacent_window w242P 436 w242Q w242N w242U 10 2
    w242PrimeP w242PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w242Complete : intervalExcluded 2 w242U :=
  intervalExcluded_join _ _ _ _ w241Complete w242Window (by decide +kernel)
theorem gap_at_least_three_w242 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w242U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w242Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w242PrimeQ
#print axioms w242Window
#print axioms gap_at_least_three_w242
end Erdos287
