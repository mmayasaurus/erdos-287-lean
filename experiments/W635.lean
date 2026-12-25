module
public import W634
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w635P : Nat := 6688793
def w635H : Nat := w635P^493
def w635N : Nat := 2*w635H
def w635Q : Nat := w635N+1
def w635U : Nat := 13590*(w635N/5000)
private theorem w635BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w635BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w635BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w635BasePrime2621 : Nat.Prime 2621 := by norm_num
private theorem w635BasePrime6688793 : Nat.Prime 6688793 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(11,1),(29,1),(2621,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w635BasePrime2 | exact w635BasePrime11 | exact w635BasePrime29 | exact w635BasePrime2621
  · decide +kernel
theorem w635PrimeP : w635P.Prime := w635BasePrime6688793
theorem w635PrimeQ : w635Q.Prime :=
  prime_power_pocklington_fast w635P 493 w635Q 2 w635PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w635Window : intervalExcluded (w635N+1) w635U :=
  prime_power_adjacent_window w635P 492 w635Q w635N w635U 5 2
    w635PrimeP w635PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w635Complete : intervalExcluded 2 w635U :=
  intervalExcluded_join _ _ _ _ w634Complete w635Window (by decide +kernel)
theorem gap_at_least_three_w635 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w635U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w635Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w635PrimeQ
#print axioms w635Window
#print axioms gap_at_least_three_w635
end Erdos287
