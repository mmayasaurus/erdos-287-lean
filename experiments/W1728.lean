module
public import W1727
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1728P : Nat := 39330803
def w1728H : Nat := w1728P^470
def w1728N : Nat := 4*w1728H
def w1728Q : Nat := w1728N+1
def w1728U : Nat := 13590*(w1728N/5000)
private theorem w1728BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1728BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1728BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1728BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1728BasePrime7393 : Nat.Prime 7393 := by norm_num
private theorem w1728BasePrime1404671 : Nat.Prime 1404671 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(19,1),(7393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1728BasePrime2 | exact w1728BasePrime5 | exact w1728BasePrime19 | exact w1728BasePrime7393
  · decide +kernel
private theorem w1728BasePrime2809343 : Nat.Prime 2809343 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1404671,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1728BasePrime2 | exact w1728BasePrime1404671
  · decide +kernel
private theorem w1728BasePrime39330803 : Nat.Prime 39330803 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(2809343,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1728BasePrime2 | exact w1728BasePrime7 | exact w1728BasePrime2809343
  · decide +kernel
theorem w1728PrimeP : w1728P.Prime := w1728BasePrime39330803
theorem w1728PrimeQ : w1728Q.Prime :=
  prime_power_pocklington_fast w1728P 470 w1728Q 2 w1728PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1728Window : intervalExcluded (w1728N+1) w1728U :=
  prime_power_adjacent_window w1728P 469 w1728Q w1728N w1728U 10 2
    w1728PrimeP w1728PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1728Complete : intervalExcluded 2 w1728U :=
  intervalExcluded_join _ _ _ _ w1727Complete w1728Window (by decide +kernel)
theorem gap_at_least_three_w1728 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1728U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1728Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1728PrimeQ
#print axioms w1728Window
#print axioms gap_at_least_three_w1728
end Erdos287
