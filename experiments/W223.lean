module
public import W222
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w223P : Nat := 1597723
def w223H : Nat := w223P^530
def w223N : Nat := 4*w223H
def w223Q : Nat := w223N+1
def w223U : Nat := 13590*(w223N/5000)
private theorem w223BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w223BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w223BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w223BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w223BasePrime349 : Nat.Prime 349 := by norm_num
private theorem w223BasePrime1597723 : Nat.Prime 1597723 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(109,1),(349,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w223BasePrime2 | exact w223BasePrime3 | exact w223BasePrime7 | exact w223BasePrime109 | exact w223BasePrime349
  · decide +kernel
theorem w223PrimeP : w223P.Prime := w223BasePrime1597723
theorem w223PrimeQ : w223Q.Prime :=
  prime_power_pocklington_fast w223P 530 w223Q 2 w223PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w223Window : intervalExcluded (w223N+1) w223U :=
  prime_power_adjacent_window w223P 529 w223Q w223N w223U 10 2
    w223PrimeP w223PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w223Complete : intervalExcluded 2 w223U :=
  intervalExcluded_join _ _ _ _ w222Complete w223Window (by decide +kernel)
theorem gap_at_least_three_w223 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w223U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w223Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w223PrimeQ
#print axioms w223Window
#print axioms gap_at_least_three_w223
end Erdos287
