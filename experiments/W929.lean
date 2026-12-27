module
public import W928
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w929P : Nat := 50802317
def w929H : Nat := w929P^444
def w929N : Nat := 2*w929H
def w929Q : Nat := w929N-1
def w929U : Nat := 13590*(w929Q/5000)
private theorem w929BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w929BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w929BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w929BasePrime4093 : Nat.Prime 4093 := by norm_num
private theorem w929BasePrime50802317 : Nat.Prime 50802317 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(29,1),(107,1),(4093,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w929BasePrime2 | exact w929BasePrime29 | exact w929BasePrime107 | exact w929BasePrime4093
  · decide +kernel
theorem w929PrimeP : w929P.Prime := w929BasePrime50802317
theorem w929PrimeQ : w929Q.Prime :=
  companion_pair_pocklington w929P 444 w929Q w929N 9 11368 w929PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w929Window : intervalExcluded (w929Q+1) w929U :=
  prime_power_adjacent_window_both w929Q 0 w929P 443 w929Q w929U 2 5
    w929PrimeQ w929PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w929Complete : intervalExcluded 2 w929U :=
  intervalExcluded_join _ _ _ _ w928Complete w929Window (by decide +kernel)
theorem gap_at_least_three_w929 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w929U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w929Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w929PrimeQ
#print axioms w929Window
#print axioms gap_at_least_three_w929
end Erdos287
