module
public import W1122
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1123P : Nat := 46522633
def w1123H : Nat := w1123P^451
def w1123N : Nat := 4*w1123H
def w1123Q : Nat := w1123N+1
def w1123U : Nat := 13590*(w1123N/5000)
private theorem w1123BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1123BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1123BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1123BasePrime149111 : Nat.Prime 149111 := by norm_num
private theorem w1123BasePrime46522633 : Nat.Prime 46522633 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(13,1),(149111,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1123BasePrime2 | exact w1123BasePrime3 | exact w1123BasePrime13 | exact w1123BasePrime149111
  · decide +kernel
theorem w1123PrimeP : w1123P.Prime := w1123BasePrime46522633
theorem w1123PrimeQ : w1123Q.Prime :=
  prime_power_pocklington_fast w1123P 451 w1123Q 2 w1123PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1123Window : intervalExcluded (w1123N+1) w1123U :=
  prime_power_adjacent_window w1123P 450 w1123Q w1123N w1123U 10 2
    w1123PrimeP w1123PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1123Complete : intervalExcluded 2 w1123U :=
  intervalExcluded_join _ _ _ _ w1122Complete w1123Window (by decide +kernel)
theorem gap_at_least_three_w1123 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1123U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1123Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1123PrimeQ
#print axioms w1123Window
#print axioms gap_at_least_three_w1123
end Erdos287
