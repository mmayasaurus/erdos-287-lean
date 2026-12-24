module
public import W333
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w334P : Nat := 167067695273
def w334H : Nat := w334P^295
def w334N : Nat := 8*w334H
def w334Q : Nat := w334N+1
def w334U : Nat := 13590*(w334N/5000)
private theorem w334BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w334BasePrime1471 : Nat.Prime 1471 := by norm_num
private theorem w334BasePrime757 : Nat.Prime 757 := by norm_num
private theorem w334BasePrime9377 : Nat.Prime 9377 := by norm_num
private theorem w334BasePrime14196779 : Nat.Prime 14196779 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(757,1),(9377,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w334BasePrime2 | exact w334BasePrime757 | exact w334BasePrime9377
  · decide +kernel
private theorem w334BasePrime167067695273 : Nat.Prime 167067695273 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(1471,1),(14196779,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w334BasePrime2 | exact w334BasePrime1471 | exact w334BasePrime14196779
  · decide +kernel
theorem w334PrimeP : w334P.Prime := w334BasePrime167067695273
theorem w334PrimeQ : w334Q.Prime :=
  prime_power_pocklington_fast w334P 295 w334Q 2 w334PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w334Window : intervalExcluded (w334N+1) w334U :=
  prime_power_adjacent_window w334P 294 w334Q w334N w334U 21 2
    w334PrimeP w334PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w334Complete : intervalExcluded 2 w334U :=
  intervalExcluded_join _ _ _ _ w333Complete w334Window (by decide +kernel)
theorem gap_at_least_three_w334 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w334U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w334Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w334PrimeQ
#print axioms w334Window
#print axioms gap_at_least_three_w334
end Erdos287
