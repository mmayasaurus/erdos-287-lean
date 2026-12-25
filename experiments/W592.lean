module
public import W591
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w592P : Nat := 14612033543099
def w592H : Nat := w592P^255
def w592N : Nat := 2*w592H
def w592Q : Nat := w592N+1
def w592U : Nat := 13590*(w592N/5000)
private theorem w592BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w592BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w592BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w592BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w592BasePrime2053 : Nat.Prime 2053 := by norm_num
private theorem w592BasePrime20507 : Nat.Prime 20507 := by norm_num
private theorem w592BasePrime336806969 : Nat.Prime 336806969 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(2053,1),(20507,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w592BasePrime2 | exact w592BasePrime2053 | exact w592BasePrime20507
  · decide +kernel
private theorem w592BasePrime7306016771549 : Nat.Prime 7306016771549 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(17,1),(29,1),(336806969,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w592BasePrime2 | exact w592BasePrime11 | exact w592BasePrime17 | exact w592BasePrime29 | exact w592BasePrime336806969
  · decide +kernel
private theorem w592BasePrime14612033543099 : Nat.Prime 14612033543099 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7306016771549,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w592BasePrime2 | exact w592BasePrime7306016771549
  · decide +kernel
theorem w592PrimeP : w592P.Prime := w592BasePrime14612033543099
theorem w592PrimeQ : w592Q.Prime :=
  prime_power_pocklington_fast w592P 255 w592Q 2 w592PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w592Window : intervalExcluded (w592N+1) w592U :=
  prime_power_adjacent_window w592P 254 w592Q w592N w592U 5 2
    w592PrimeP w592PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w592Complete : intervalExcluded 2 w592U :=
  intervalExcluded_join _ _ _ _ w591Complete w592Window (by decide +kernel)
theorem gap_at_least_three_w592 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w592U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w592Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w592PrimeQ
#print axioms w592Window
#print axioms gap_at_least_three_w592
end Erdos287
