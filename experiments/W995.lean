module
public import W994
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w995P : Nat := 205954709
def w995H : Nat := w995P^413
def w995N : Nat := 2*w995H
def w995Q : Nat := w995N+1
def w995U : Nat := 13590*(w995N/5000)
private theorem w995BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w995BasePrime1697 : Nat.Prime 1697 := by norm_num
private theorem w995BasePrime30341 : Nat.Prime 30341 := by norm_num
private theorem w995BasePrime205954709 : Nat.Prime 205954709 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(1697,1),(30341,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w995BasePrime2 | exact w995BasePrime1697 | exact w995BasePrime30341
  · decide +kernel
theorem w995PrimeP : w995P.Prime := w995BasePrime205954709
theorem w995PrimeQ : w995Q.Prime :=
  prime_power_pocklington_fast w995P 413 w995Q 2 w995PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w995Window : intervalExcluded (w995N+1) w995U :=
  prime_power_adjacent_window w995P 412 w995Q w995N w995U 5 2
    w995PrimeP w995PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w995Complete : intervalExcluded 2 w995U :=
  intervalExcluded_join _ _ _ _ w994Complete w995Window (by decide +kernel)
theorem gap_at_least_three_w995 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w995U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w995Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w995PrimeQ
#print axioms w995Window
#print axioms gap_at_least_three_w995
end Erdos287
