module
public import W431
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w432P : Nat := 44973757
def w432H : Nat := w432P^435
def w432N : Nat := 4*w432H
def w432Q : Nat := w432N+1
def w432U : Nat := 13590*(w432N/5000)
private theorem w432BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w432BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w432BasePrime839 : Nat.Prime 839 := by norm_num
private theorem w432BasePrime1489 : Nat.Prime 1489 := by norm_num
private theorem w432BasePrime44973757 : Nat.Prime 44973757 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(839,1),(1489,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w432BasePrime2 | exact w432BasePrime3 | exact w432BasePrime839 | exact w432BasePrime1489
  · decide +kernel
theorem w432PrimeP : w432P.Prime := w432BasePrime44973757
theorem w432PrimeQ : w432Q.Prime :=
  prime_power_pocklington_fast w432P 435 w432Q 2 w432PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w432Window : intervalExcluded (w432N+1) w432U :=
  prime_power_adjacent_window w432P 434 w432Q w432N w432U 10 2
    w432PrimeP w432PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w432Complete : intervalExcluded 2 w432U :=
  intervalExcluded_join _ _ _ _ w431Complete w432Window (by decide +kernel)
theorem gap_at_least_three_w432 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w432U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w432Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w432PrimeQ
#print axioms w432Window
#print axioms gap_at_least_three_w432
end Erdos287
