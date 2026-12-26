module
public import W701
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w702P : Nat := 53034920083
def w702H : Nat := w702P^315
def w702N : Nat := 4*w702H
def w702Q : Nat := w702N+1
def w702U : Nat := 13590*(w702N/5000)
private theorem w702BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w702BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w702BasePrime1013 : Nat.Prime 1013 := by norm_num
private theorem w702BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w702BasePrime1487 : Nat.Prime 1487 := by norm_num
private theorem w702BasePrime2908573 : Nat.Prime 2908573 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(163,1),(1487,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w702BasePrime2 | exact w702BasePrime3 | exact w702BasePrime163 | exact w702BasePrime1487
  · decide +kernel
private theorem w702BasePrime53034920083 : Nat.Prime 53034920083 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(1013,1),(2908573,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w702BasePrime2 | exact w702BasePrime3 | exact w702BasePrime1013 | exact w702BasePrime2908573
  · decide +kernel
theorem w702PrimeP : w702P.Prime := w702BasePrime53034920083
theorem w702PrimeQ : w702Q.Prime :=
  prime_power_pocklington_fast w702P 315 w702Q 2 w702PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w702Window : intervalExcluded (w702N+1) w702U :=
  prime_power_adjacent_window w702P 314 w702Q w702N w702U 10 2
    w702PrimeP w702PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w702Complete : intervalExcluded 2 w702U :=
  intervalExcluded_join _ _ _ _ w701Complete w702Window (by decide +kernel)
theorem gap_at_least_three_w702 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w702U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w702Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w702PrimeQ
#print axioms w702Window
#print axioms gap_at_least_three_w702
end Erdos287
