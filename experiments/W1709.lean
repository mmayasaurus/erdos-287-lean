module
public import W1708
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1709P : Nat := 3949180936817
def w1709H : Nat := w1709P^283
def w1709N : Nat := 6*w1709H
def w1709Q : Nat := w1709N+1
def w1709U : Nat := 13590*(w1709N/5000)
private theorem w1709BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1709BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1709BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1709BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1709BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1709BasePrime811 : Nat.Prime 811 := by norm_num
private theorem w1709BasePrime1647953 : Nat.Prime 1647953 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(127,1),(811,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1709BasePrime2 | exact w1709BasePrime127 | exact w1709BasePrime811
  · decide +kernel
private theorem w1709BasePrime10731469937 : Nat.Prime 10731469937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(11,1),(37,1),(1647953,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1709BasePrime2 | exact w1709BasePrime11 | exact w1709BasePrime37 | exact w1709BasePrime1647953
  · decide +kernel
private theorem w1709BasePrime3949180936817 : Nat.Prime 3949180936817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(23,1),(10731469937,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1709BasePrime2 | exact w1709BasePrime23 | exact w1709BasePrime10731469937
  · decide +kernel
theorem w1709PrimeP : w1709P.Prime := w1709BasePrime3949180936817
theorem w1709PrimeQ : w1709Q.Prime :=
  prime_power_pocklington_fast w1709P 283 w1709Q 2 w1709PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1709Window : intervalExcluded (w1709N+1) w1709U :=
  prime_power_adjacent_window w1709P 282 w1709Q w1709N w1709U 16 2
    w1709PrimeP w1709PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1709Complete : intervalExcluded 2 w1709U :=
  intervalExcluded_join _ _ _ _ w1708Complete w1709Window (by decide +kernel)
theorem gap_at_least_three_w1709 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1709U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1709Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1709PrimeQ
#print axioms w1709Window
#print axioms gap_at_least_three_w1709
end Erdos287
