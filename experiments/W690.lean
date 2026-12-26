module
public import W689
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w690P : Nat := 4159223
def w690H : Nat := w690P^510
def w690N : Nat := 4*w690H
def w690Q : Nat := w690N+1
def w690U : Nat := 13590*(w690N/5000)
private theorem w690BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w690BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w690BasePrime19079 : Nat.Prime 19079 := by norm_num
private theorem w690BasePrime4159223 : Nat.Prime 4159223 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(109,1),(19079,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w690BasePrime2 | exact w690BasePrime109 | exact w690BasePrime19079
  · decide +kernel
theorem w690PrimeP : w690P.Prime := w690BasePrime4159223
theorem w690PrimeQ : w690Q.Prime :=
  prime_power_pocklington_fast w690P 510 w690Q 2 w690PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w690Window : intervalExcluded (w690N+1) w690U :=
  prime_power_adjacent_window w690P 509 w690Q w690N w690U 10 2
    w690PrimeP w690PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w690Complete : intervalExcluded 2 w690U :=
  intervalExcluded_join _ _ _ _ w689Complete w690Window (by decide +kernel)
theorem gap_at_least_three_w690 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w690U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w690Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w690PrimeQ
#print axioms w690Window
#print axioms gap_at_least_three_w690
end Erdos287
