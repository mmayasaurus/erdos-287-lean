module
public import W445
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w446P : Nat := 234295718227
def w446H : Nat := w446P^293
def w446N : Nat := 4*w446H
def w446Q : Nat := w446N+1
def w446U : Nat := 13590*(w446N/5000)
private theorem w446BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w446BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w446BasePrime1129 : Nat.Prime 1129 := by norm_num
private theorem w446BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w446BasePrime524053 : Nat.Prime 524053 := by norm_num
private theorem w446BasePrime34587499 : Nat.Prime 34587499 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(524053,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w446BasePrime2 | exact w446BasePrime3 | exact w446BasePrime11 | exact w446BasePrime524053
  · decide +kernel
private theorem w446BasePrime234295718227 : Nat.Prime 234295718227 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(1129,1),(34587499,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w446BasePrime2 | exact w446BasePrime3 | exact w446BasePrime1129 | exact w446BasePrime34587499
  · decide +kernel
theorem w446PrimeP : w446P.Prime := w446BasePrime234295718227
theorem w446PrimeQ : w446Q.Prime :=
  prime_power_pocklington_fast w446P 293 w446Q 2 w446PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w446Window : intervalExcluded (w446N+1) w446U :=
  prime_power_adjacent_window w446P 292 w446Q w446N w446U 10 2
    w446PrimeP w446PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w446Complete : intervalExcluded 2 w446U :=
  intervalExcluded_join _ _ _ _ w445Complete w446Window (by decide +kernel)
theorem gap_at_least_three_w446 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w446U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w446Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w446PrimeQ
#print axioms w446Window
#print axioms gap_at_least_three_w446
end Erdos287
