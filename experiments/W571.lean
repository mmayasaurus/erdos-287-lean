module
public import W570
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w571P : Nat := 19521427
def w571H : Nat := w571P^460
def w571N : Nat := 6*w571H
def w571Q : Nat := w571N+1
def w571U : Nat := 13590*(w571N/5000)
private theorem w571BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w571BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w571BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w571BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w571BasePrime1459 : Nat.Prime 1459 := by norm_num
private theorem w571BasePrime3253571 : Nat.Prime 3253571 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(223,1),(1459,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w571BasePrime2 | exact w571BasePrime5 | exact w571BasePrime223 | exact w571BasePrime1459
  · decide +kernel
private theorem w571BasePrime19521427 : Nat.Prime 19521427 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(3253571,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w571BasePrime2 | exact w571BasePrime3 | exact w571BasePrime3253571
  · decide +kernel
theorem w571PrimeP : w571P.Prime := w571BasePrime19521427
theorem w571PrimeQ : w571Q.Prime :=
  prime_power_pocklington_fast w571P 460 w571Q 2 w571PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w571Window : intervalExcluded (w571N+1) w571U :=
  prime_power_adjacent_window w571P 459 w571Q w571N w571U 16 2
    w571PrimeP w571PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w571Complete : intervalExcluded 2 w571U :=
  intervalExcluded_join _ _ _ _ w570Complete w571Window (by decide +kernel)
theorem gap_at_least_three_w571 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w571U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w571Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w571PrimeQ
#print axioms w571Window
#print axioms gap_at_least_three_w571
end Erdos287
