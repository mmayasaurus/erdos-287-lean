module
public import W872
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w873P : Nat := 5504320043
def w873H : Nat := w873P^350
def w873N : Nat := 4*w873H
def w873Q : Nat := w873N+1
def w873U : Nat := 13590*(w873N/5000)
private theorem w873BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w873BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w873BasePrime397 : Nat.Prime 397 := by norm_num
private theorem w873BasePrime533261 : Nat.Prime 533261 := by norm_num
private theorem w873BasePrime5504320043 : Nat.Prime 5504320043 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(397,1),(533261,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w873BasePrime2 | exact w873BasePrime13 | exact w873BasePrime397 | exact w873BasePrime533261
  · decide +kernel
theorem w873PrimeP : w873P.Prime := w873BasePrime5504320043
theorem w873PrimeQ : w873Q.Prime :=
  prime_power_pocklington_fast w873P 350 w873Q 2 w873PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w873Window : intervalExcluded (w873N+1) w873U :=
  prime_power_adjacent_window w873P 349 w873Q w873N w873U 10 2
    w873PrimeP w873PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w873Complete : intervalExcluded 2 w873U :=
  intervalExcluded_join _ _ _ _ w872Complete w873Window (by decide +kernel)
theorem gap_at_least_three_w873 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w873U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w873Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w873PrimeQ
#print axioms w873Window
#print axioms gap_at_least_three_w873
end Erdos287
