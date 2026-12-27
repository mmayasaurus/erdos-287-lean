module
public import W1043
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1044P : Nat := 425450209
def w1044H : Nat := w1044P^399
def w1044N : Nat := 4*w1044H
def w1044Q : Nat := w1044N+1
def w1044U : Nat := 13590*(w1044N/5000)
private theorem w1044BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1044BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1044BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w1044BasePrime23203 : Nat.Prime 23203 := by norm_num
private theorem w1044BasePrime425450209 : Nat.Prime 425450209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,5),(3,1),(191,1),(23203,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1044BasePrime2 | exact w1044BasePrime3 | exact w1044BasePrime191 | exact w1044BasePrime23203
  · decide +kernel
theorem w1044PrimeP : w1044P.Prime := w1044BasePrime425450209
theorem w1044PrimeQ : w1044Q.Prime :=
  prime_power_pocklington_fast w1044P 399 w1044Q 2 w1044PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1044Window : intervalExcluded (w1044N+1) w1044U :=
  prime_power_adjacent_window w1044P 398 w1044Q w1044N w1044U 10 2
    w1044PrimeP w1044PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1044Complete : intervalExcluded 2 w1044U :=
  intervalExcluded_join _ _ _ _ w1043Complete w1044Window (by decide +kernel)
theorem gap_at_least_three_w1044 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1044U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1044Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1044PrimeQ
#print axioms w1044Window
#print axioms gap_at_least_three_w1044
end Erdos287
