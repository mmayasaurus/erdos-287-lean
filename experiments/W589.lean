module
public import W588
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w589P : Nat := 4991653
def w589H : Nat := w589P^501
def w589N : Nat := 4*w589H
def w589Q : Nat := w589N+1
def w589U : Nat := 13590*(w589N/5000)
private theorem w589BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w589BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w589BasePrime46219 : Nat.Prime 46219 := by norm_num
private theorem w589BasePrime4991653 : Nat.Prime 4991653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(46219,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w589BasePrime2 | exact w589BasePrime3 | exact w589BasePrime46219
  · decide +kernel
theorem w589PrimeP : w589P.Prime := w589BasePrime4991653
theorem w589PrimeQ : w589Q.Prime :=
  prime_power_pocklington_fast w589P 501 w589Q 2 w589PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w589Window : intervalExcluded (w589N+1) w589U :=
  prime_power_adjacent_window w589P 500 w589Q w589N w589U 10 2
    w589PrimeP w589PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w589Complete : intervalExcluded 2 w589U :=
  intervalExcluded_join _ _ _ _ w588Complete w589Window (by decide +kernel)
theorem gap_at_least_three_w589 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w589U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w589Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w589PrimeQ
#print axioms w589Window
#print axioms gap_at_least_three_w589
end Erdos287
