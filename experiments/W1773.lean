module
public import W1772
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1773P : Nat := 93184079
def w1773H : Nat := w1773P^449
def w1773N : Nat := 2*w1773H
def w1773Q : Nat := w1773N+1
def w1773U : Nat := 13590*(w1773N/5000)
private theorem w1773BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1773BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1773BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1773BasePrime115613 : Nat.Prime 115613 := by norm_num
private theorem w1773BasePrime93184079 : Nat.Prime 93184079 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(13,1),(31,1),(115613,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1773BasePrime2 | exact w1773BasePrime13 | exact w1773BasePrime31 | exact w1773BasePrime115613
  · decide +kernel
theorem w1773PrimeP : w1773P.Prime := w1773BasePrime93184079
theorem w1773PrimeQ : w1773Q.Prime :=
  prime_power_pocklington_fast w1773P 449 w1773Q 2 w1773PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1773Window : intervalExcluded (w1773N+1) w1773U :=
  prime_power_adjacent_window w1773P 448 w1773Q w1773N w1773U 5 2
    w1773PrimeP w1773PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1773Complete : intervalExcluded 2 w1773U :=
  intervalExcluded_join _ _ _ _ w1772Complete w1773Window (by decide +kernel)
theorem gap_at_least_three_w1773 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1773U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1773Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1773PrimeQ
#print axioms w1773Window
#print axioms gap_at_least_three_w1773
end Erdos287
