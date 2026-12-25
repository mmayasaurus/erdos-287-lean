module
public import W437
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w438P : Nat := 6638748367
def w438H : Nat := w438P^339
def w438N : Nat := 6*w438H
def w438Q : Nat := w438N+1
def w438U : Nat := 13590*(w438N/5000)
private theorem w438BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w438BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w438BasePrime4177 : Nat.Prime 4177 := by norm_num
private theorem w438BasePrime264893 : Nat.Prime 264893 := by norm_num
private theorem w438BasePrime6638748367 : Nat.Prime 6638748367 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(4177,1),(264893,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w438BasePrime2 | exact w438BasePrime3 | exact w438BasePrime4177 | exact w438BasePrime264893
  · decide +kernel
theorem w438PrimeP : w438P.Prime := w438BasePrime6638748367
theorem w438PrimeQ : w438Q.Prime :=
  prime_power_pocklington_fast w438P 339 w438Q 2 w438PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w438Window : intervalExcluded (w438N+1) w438U :=
  prime_power_adjacent_window w438P 338 w438Q w438N w438U 16 2
    w438PrimeP w438PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w438Complete : intervalExcluded 2 w438U :=
  intervalExcluded_join _ _ _ _ w437Complete w438Window (by decide +kernel)
theorem gap_at_least_three_w438 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w438U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w438Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w438PrimeQ
#print axioms w438Window
#print axioms gap_at_least_three_w438
end Erdos287
