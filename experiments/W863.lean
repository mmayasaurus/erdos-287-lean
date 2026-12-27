module
public import W862
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w863P : Nat := 1519173911
def w863H : Nat := w863P^371
def w863N : Nat := 8*w863H
def w863Q : Nat := w863N+1
def w863U : Nat := 13590*(w863N/5000)
private theorem w863BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w863BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w863BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w863BasePrime1223 : Nat.Prime 1223 := by norm_num
private theorem w863BasePrime4007 : Nat.Prime 4007 := by norm_num
private theorem w863BasePrime1519173911 : Nat.Prime 1519173911 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(31,1),(1223,1),(4007,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w863BasePrime2 | exact w863BasePrime5 | exact w863BasePrime31 | exact w863BasePrime1223 | exact w863BasePrime4007
  · decide +kernel
theorem w863PrimeP : w863P.Prime := w863BasePrime1519173911
theorem w863PrimeQ : w863Q.Prime :=
  prime_power_pocklington_fast w863P 371 w863Q 2 w863PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w863Window : intervalExcluded (w863N+1) w863U :=
  prime_power_adjacent_window w863P 370 w863Q w863N w863U 21 2
    w863PrimeP w863PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w863Complete : intervalExcluded 2 w863U :=
  intervalExcluded_join _ _ _ _ w862Complete w863Window (by decide +kernel)
theorem gap_at_least_three_w863 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w863U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w863Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w863PrimeQ
#print axioms w863Window
#print axioms gap_at_least_three_w863
end Erdos287
