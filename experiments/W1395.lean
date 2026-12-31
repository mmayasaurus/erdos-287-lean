module
public import W1394
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1395P : Nat := 6352015912117
def w1395H : Nat := w1395P^274
def w1395N : Nat := 4*w1395H
def w1395Q : Nat := w1395N+1
def w1395U : Nat := 13590*(w1395N/5000)
private theorem w1395BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1395BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1395BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1395BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1395BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w1395BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1395BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w1395BasePrime5222323 : Nat.Prime 5222323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(7,2),(31,1),(191,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1395BasePrime2 | exact w1395BasePrime3 | exact w1395BasePrime7 | exact w1395BasePrime31 | exact w1395BasePrime191
  · decide +kernel
private theorem w1395BasePrime9452404631 : Nat.Prime 9452404631 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(181,1),(5222323,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1395BasePrime2 | exact w1395BasePrime5 | exact w1395BasePrime181 | exact w1395BasePrime5222323
  · decide +kernel
private theorem w1395BasePrime75619237049 : Nat.Prime 75619237049 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(9452404631,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1395BasePrime2 | exact w1395BasePrime9452404631
  · decide +kernel
private theorem w1395BasePrime6352015912117 : Nat.Prime 6352015912117 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,2),(3,1),(7,1),(75619237049,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1395BasePrime2 | exact w1395BasePrime3 | exact w1395BasePrime7 | exact w1395BasePrime75619237049
  · decide +kernel
theorem w1395PrimeP : w1395P.Prime := w1395BasePrime6352015912117
theorem w1395PrimeQ : w1395Q.Prime :=
  prime_power_pocklington_fast w1395P 274 w1395Q 2 w1395PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1395Window : intervalExcluded (w1395N+1) w1395U :=
  prime_power_adjacent_window w1395P 273 w1395Q w1395N w1395U 10 2
    w1395PrimeP w1395PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1395Complete : intervalExcluded 2 w1395U :=
  intervalExcluded_join _ _ _ _ w1394Complete w1395Window (by decide +kernel)
theorem gap_at_least_three_w1395 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1395U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1395Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1395PrimeQ
#print axioms w1395Window
#print axioms gap_at_least_three_w1395
end Erdos287
