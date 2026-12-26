module
public import W763
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w764P : Nat := 1084381609
def w764H : Nat := w764P^375
def w764N : Nat := 4*w764H
def w764Q : Nat := w764N+1
def w764U : Nat := 13590*(w764N/5000)
private theorem w764BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w764BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w764BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w764BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w764BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w764BasePrime9293 : Nat.Prime 9293 := by norm_num
private theorem w764BasePrime45182567 : Nat.Prime 45182567 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(13,1),(17,1),(9293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w764BasePrime2 | exact w764BasePrime11 | exact w764BasePrime13 | exact w764BasePrime17 | exact w764BasePrime9293
  · decide +kernel
private theorem w764BasePrime1084381609 : Nat.Prime 1084381609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,3),(3,1),(45182567,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w764BasePrime2 | exact w764BasePrime3 | exact w764BasePrime45182567
  · decide +kernel
theorem w764PrimeP : w764P.Prime := w764BasePrime1084381609
theorem w764PrimeQ : w764Q.Prime :=
  prime_power_pocklington_fast w764P 375 w764Q 2 w764PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w764Window : intervalExcluded (w764N+1) w764U :=
  prime_power_adjacent_window w764P 374 w764Q w764N w764U 10 2
    w764PrimeP w764PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w764Complete : intervalExcluded 2 w764U :=
  intervalExcluded_join _ _ _ _ w763Complete w764Window (by decide +kernel)
theorem gap_at_least_three_w764 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w764U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w764Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w764PrimeQ
#print axioms w764Window
#print axioms gap_at_least_three_w764
end Erdos287
