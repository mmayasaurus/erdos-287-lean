module
public import W585
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w586P : Nat := 1294753
def w586H : Nat := w586P^549
def w586N : Nat := 4*w586H
def w586Q : Nat := w586N+1
def w586U : Nat := 13590*(w586N/5000)
private theorem w586BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w586BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w586BasePrime13487 : Nat.Prime 13487 := by norm_num
private theorem w586BasePrime1294753 : Nat.Prime 1294753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,5),(3,1),(13487,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w586BasePrime2 | exact w586BasePrime3 | exact w586BasePrime13487
  · decide +kernel
theorem w586PrimeP : w586P.Prime := w586BasePrime1294753
theorem w586PrimeQ : w586Q.Prime :=
  prime_power_pocklington_fast w586P 549 w586Q 2 w586PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w586Window : intervalExcluded (w586N+1) w586U :=
  prime_power_adjacent_window w586P 548 w586Q w586N w586U 10 2
    w586PrimeP w586PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w586Complete : intervalExcluded 2 w586U :=
  intervalExcluded_join _ _ _ _ w585Complete w586Window (by decide +kernel)
theorem gap_at_least_three_w586 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w586U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w586Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w586PrimeQ
#print axioms w586Window
#print axioms gap_at_least_three_w586
end Erdos287
