module
public import W436
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w437P : Nat := 191942557
def w437H : Nat := w437P^402
def w437N : Nat := 4*w437H
def w437Q : Nat := w437N+1
def w437U : Nat := 13590*(w437N/5000)
private theorem w437BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w437BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w437BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w437BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w437BasePrime769 : Nat.Prime 769 := by norm_num
private theorem w437BasePrime1230401 : Nat.Prime 1230401 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,6),(5,2),(769,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w437BasePrime2 | exact w437BasePrime5 | exact w437BasePrime769
  · decide +kernel
private theorem w437BasePrime191942557 : Nat.Prime 191942557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,2),(3,1),(13,1),(1230401,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w437BasePrime2 | exact w437BasePrime3 | exact w437BasePrime13 | exact w437BasePrime1230401
  · decide +kernel
theorem w437PrimeP : w437P.Prime := w437BasePrime191942557
theorem w437PrimeQ : w437Q.Prime :=
  prime_power_pocklington_fast w437P 402 w437Q 2 w437PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w437Window : intervalExcluded (w437N+1) w437U :=
  prime_power_adjacent_window w437P 401 w437Q w437N w437U 10 2
    w437PrimeP w437PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w437Complete : intervalExcluded 2 w437U :=
  intervalExcluded_join _ _ _ _ w436Complete w437Window (by decide +kernel)
theorem gap_at_least_three_w437 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w437U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w437Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w437PrimeQ
#print axioms w437Window
#print axioms gap_at_least_three_w437
end Erdos287
