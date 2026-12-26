module
public import W747
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w748P : Nat := 65516752331
def w748H : Nat := w748P^313
def w748N : Nat := 6*w748H
def w748Q : Nat := w748N+1
def w748U : Nat := 13590*(w748N/5000)
private theorem w748BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w748BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w748BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w748BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w748BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w748BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w748BasePrime701 : Nat.Prime 701 := by norm_num
private theorem w748BasePrime1118797 : Nat.Prime 1118797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(7,1),(19,1),(701,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w748BasePrime2 | exact w748BasePrime3 | exact w748BasePrime7 | exact w748BasePrime19 | exact w748BasePrime701
  · decide +kernel
private theorem w748BasePrime6551675233 : Nat.Prime 6551675233 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(61,1),(1118797,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w748BasePrime2 | exact w748BasePrime3 | exact w748BasePrime61 | exact w748BasePrime1118797
  · decide +kernel
private theorem w748BasePrime65516752331 : Nat.Prime 65516752331 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(6551675233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w748BasePrime2 | exact w748BasePrime5 | exact w748BasePrime6551675233
  · decide +kernel
theorem w748PrimeP : w748P.Prime := w748BasePrime65516752331
theorem w748PrimeQ : w748Q.Prime :=
  prime_power_pocklington_fast w748P 313 w748Q 2 w748PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w748Window : intervalExcluded (w748N+1) w748U :=
  prime_power_adjacent_window w748P 312 w748Q w748N w748U 16 2
    w748PrimeP w748PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w748Complete : intervalExcluded 2 w748U :=
  intervalExcluded_join _ _ _ _ w747Complete w748Window (by decide +kernel)
theorem gap_at_least_three_w748 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w748U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w748Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w748PrimeQ
#print axioms w748Window
#print axioms gap_at_least_three_w748
end Erdos287
