module
public import W532
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w533P : Nat := 25224707
def w533H : Nat := w533P^452
def w533N : Nat := 6*w533H
def w533Q : Nat := w533N+1
def w533U : Nat := 13590*(w533N/5000)
private theorem w533BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w533BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w533BasePrime431 : Nat.Prime 431 := by norm_num
private theorem w533BasePrime2251 : Nat.Prime 2251 := by norm_num
private theorem w533BasePrime25224707 : Nat.Prime 25224707 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(431,1),(2251,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w533BasePrime2 | exact w533BasePrime13 | exact w533BasePrime431 | exact w533BasePrime2251
  · decide +kernel
theorem w533PrimeP : w533P.Prime := w533BasePrime25224707
theorem w533PrimeQ : w533Q.Prime :=
  prime_power_pocklington_fast w533P 452 w533Q 2 w533PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w533Window : intervalExcluded (w533N+1) w533U :=
  prime_power_adjacent_window w533P 451 w533Q w533N w533U 16 2
    w533PrimeP w533PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w533Complete : intervalExcluded 2 w533U :=
  intervalExcluded_join _ _ _ _ w532Complete w533Window (by decide +kernel)
theorem gap_at_least_three_w533 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w533U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w533Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w533PrimeQ
#print axioms w533Window
#print axioms gap_at_least_three_w533
end Erdos287
