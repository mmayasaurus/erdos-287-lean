module
public import W716
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w717P : Nat := 11402431
def w717H : Nat := w717P^479
def w717N : Nat := 6*w717H
def w717Q : Nat := w717N+1
def w717U : Nat := 13590*(w717N/5000)
private theorem w717BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w717BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w717BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w717BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w717BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w717BasePrime11402431 : Nat.Prime 11402431 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(13,3),(173,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w717BasePrime2 | exact w717BasePrime3 | exact w717BasePrime5 | exact w717BasePrime13 | exact w717BasePrime173
  · decide +kernel
theorem w717PrimeP : w717P.Prime := w717BasePrime11402431
theorem w717PrimeQ : w717Q.Prime :=
  prime_power_pocklington_fast w717P 479 w717Q 2 w717PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w717Window : intervalExcluded (w717N+1) w717U :=
  prime_power_adjacent_window w717P 478 w717Q w717N w717U 16 2
    w717PrimeP w717PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w717Complete : intervalExcluded 2 w717U :=
  intervalExcluded_join _ _ _ _ w716Complete w717Window (by decide +kernel)
theorem gap_at_least_three_w717 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w717U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w717Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w717PrimeQ
#print axioms w717Window
#print axioms gap_at_least_three_w717
end Erdos287
