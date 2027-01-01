module
public import W1534
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1535P : Nat := 410548619099
def w1535H : Nat := w1535P^304
def w1535N : Nat := 6*w1535H
def w1535Q : Nat := w1535N+1
def w1535U : Nat := 13590*(w1535N/5000)
private theorem w1535BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1535BasePrime619 : Nat.Prime 619 := by norm_num
private theorem w1535BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1535BasePrime2503 : Nat.Prime 2503 := by norm_num
private theorem w1535BasePrime13249 : Nat.Prime 13249 := by norm_num
private theorem w1535BasePrime331622471 : Nat.Prime 331622471 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(2503,1),(13249,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1535BasePrime2 | exact w1535BasePrime5 | exact w1535BasePrime2503 | exact w1535BasePrime13249
  · decide +kernel
private theorem w1535BasePrime410548619099 : Nat.Prime 410548619099 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(619,1),(331622471,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1535BasePrime2 | exact w1535BasePrime619 | exact w1535BasePrime331622471
  · decide +kernel
theorem w1535PrimeP : w1535P.Prime := w1535BasePrime410548619099
theorem w1535PrimeQ : w1535Q.Prime :=
  prime_power_pocklington_fast w1535P 304 w1535Q 2 w1535PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1535Window : intervalExcluded (w1535N+1) w1535U :=
  prime_power_adjacent_window w1535P 303 w1535Q w1535N w1535U 16 2
    w1535PrimeP w1535PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1535Complete : intervalExcluded 2 w1535U :=
  intervalExcluded_join _ _ _ _ w1534Complete w1535Window (by decide +kernel)
theorem gap_at_least_three_w1535 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1535U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1535Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1535PrimeQ
#print axioms w1535Window
#print axioms gap_at_least_three_w1535
end Erdos287
