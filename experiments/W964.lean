module
public import W963
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w964P : Nat := 20334491
def w964H : Nat := w964P^469
def w964N : Nat := 6*w964H
def w964Q : Nat := w964N+1
def w964U : Nat := 13590*(w964N/5000)
private theorem w964BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w964BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w964BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w964BasePrime184859 : Nat.Prime 184859 := by norm_num
private theorem w964BasePrime20334491 : Nat.Prime 20334491 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(11,1),(184859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w964BasePrime2 | exact w964BasePrime5 | exact w964BasePrime11 | exact w964BasePrime184859
  · decide +kernel
theorem w964PrimeP : w964P.Prime := w964BasePrime20334491
theorem w964PrimeQ : w964Q.Prime :=
  prime_power_pocklington_fast w964P 469 w964Q 2 w964PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w964Window : intervalExcluded (w964N+1) w964U :=
  prime_power_adjacent_window w964P 468 w964Q w964N w964U 16 2
    w964PrimeP w964PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w964Complete : intervalExcluded 2 w964U :=
  intervalExcluded_join _ _ _ _ w963Complete w964Window (by decide +kernel)
theorem gap_at_least_three_w964 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w964U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w964Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w964PrimeQ
#print axioms w964Window
#print axioms gap_at_least_three_w964
end Erdos287
