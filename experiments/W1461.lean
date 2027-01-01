module
public import W1460
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1461P : Nat := 6881689966867
def w1461H : Nat := w1461P^274
def w1461N : Nat := 4*w1461H
def w1461Q : Nat := w1461N+1
def w1461U : Nat := 13590*(w1461N/5000)
private theorem w1461BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1461BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1461BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1461BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1461BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1461BasePrime641 : Nat.Prime 641 := by norm_num
private theorem w1461BasePrime1093 : Nat.Prime 1093 := by norm_num
private theorem w1461BasePrime151332409 : Nat.Prime 151332409 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,3),(3,3),(641,1),(1093,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1461BasePrime2 | exact w1461BasePrime3 | exact w1461BasePrime641 | exact w1461BasePrime1093
  · decide +kernel
private theorem w1461BasePrime6881689966867 : Nat.Prime 6881689966867 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(13,1),(53,1),(151332409,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1461BasePrime2 | exact w1461BasePrime3 | exact w1461BasePrime11 | exact w1461BasePrime13 | exact w1461BasePrime53 | exact w1461BasePrime151332409
  · decide +kernel
theorem w1461PrimeP : w1461P.Prime := w1461BasePrime6881689966867
theorem w1461PrimeQ : w1461Q.Prime :=
  prime_power_pocklington_fast w1461P 274 w1461Q 2 w1461PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1461Window : intervalExcluded (w1461N+1) w1461U :=
  prime_power_adjacent_window w1461P 273 w1461Q w1461N w1461U 10 2
    w1461PrimeP w1461PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1461Complete : intervalExcluded 2 w1461U :=
  intervalExcluded_join _ _ _ _ w1460Complete w1461Window (by decide +kernel)
theorem gap_at_least_three_w1461 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1461U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1461Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1461PrimeQ
#print axioms w1461Window
#print axioms gap_at_least_three_w1461
end Erdos287
