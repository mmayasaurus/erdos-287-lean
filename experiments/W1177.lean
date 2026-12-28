module
public import W1176
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1177P : Nat := 22664238577
def w1177H : Nat := w1177P^335
def w1177N : Nat := 4*w1177H
def w1177Q : Nat := w1177N+1
def w1177U : Nat := 13590*(w1177N/5000)
private theorem w1177BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1177BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1177BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1177BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1177BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1177BasePrime59693 : Nat.Prime 59693 := by norm_num
private theorem w1177BasePrime67453091 : Nat.Prime 67453091 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(113,1),(59693,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1177BasePrime2 | exact w1177BasePrime5 | exact w1177BasePrime113 | exact w1177BasePrime59693
  · decide +kernel
private theorem w1177BasePrime22664238577 : Nat.Prime 22664238577 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,4),(3,1),(7,1),(67453091,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1177BasePrime2 | exact w1177BasePrime3 | exact w1177BasePrime7 | exact w1177BasePrime67453091
  · decide +kernel
theorem w1177PrimeP : w1177P.Prime := w1177BasePrime22664238577
theorem w1177PrimeQ : w1177Q.Prime :=
  prime_power_pocklington_fast w1177P 335 w1177Q 2 w1177PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1177Window : intervalExcluded (w1177N+1) w1177U :=
  prime_power_adjacent_window w1177P 334 w1177Q w1177N w1177U 10 2
    w1177PrimeP w1177PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1177Complete : intervalExcluded 2 w1177U :=
  intervalExcluded_join _ _ _ _ w1176Complete w1177Window (by decide +kernel)
theorem gap_at_least_three_w1177 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1177U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1177Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1177PrimeQ
#print axioms w1177Window
#print axioms gap_at_least_three_w1177
end Erdos287
