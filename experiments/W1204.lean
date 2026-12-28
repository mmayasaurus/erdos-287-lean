module
public import W1203
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1204P : Nat := 23696689
def w1204H : Nat := w1204P^471
def w1204N : Nat := 4*w1204H
def w1204Q : Nat := w1204N+1
def w1204U : Nat := 13590*(w1204N/5000)
private theorem w1204BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1204BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1204BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1204BasePrime12041 : Nat.Prime 12041 := by norm_num
private theorem w1204BasePrime23696689 : Nat.Prime 23696689 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,4),(3,1),(41,1),(12041,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1204BasePrime2 | exact w1204BasePrime3 | exact w1204BasePrime41 | exact w1204BasePrime12041
  · decide +kernel
theorem w1204PrimeP : w1204P.Prime := w1204BasePrime23696689
theorem w1204PrimeQ : w1204Q.Prime :=
  prime_power_pocklington_fast w1204P 471 w1204Q 2 w1204PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1204Window : intervalExcluded (w1204N+1) w1204U :=
  prime_power_adjacent_window w1204P 470 w1204Q w1204N w1204U 10 2
    w1204PrimeP w1204PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1204Complete : intervalExcluded 2 w1204U :=
  intervalExcluded_join _ _ _ _ w1203Complete w1204Window (by decide +kernel)
theorem gap_at_least_three_w1204 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1204U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1204Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1204PrimeQ
#print axioms w1204Window
#print axioms gap_at_least_three_w1204
end Erdos287
