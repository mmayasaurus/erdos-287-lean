module
public import W369
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w370P : Nat := 97182550559
def w370H : Nat := w370P^302
def w370N : Nat := 6*w370H
def w370Q : Nat := w370N+1
def w370U : Nat := 13590*(w370N/5000)
private theorem w370BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w370BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w370BasePrime1619 : Nat.Prime 1619 := by norm_num
private theorem w370BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w370BasePrime263273 : Nat.Prime 263273 := by norm_num
private theorem w370BasePrime1579639 : Nat.Prime 1579639 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(263273,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w370BasePrime2 | exact w370BasePrime3 | exact w370BasePrime263273
  · decide +kernel
private theorem w370BasePrime97182550559 : Nat.Prime 97182550559 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,1),(19,1),(1619,1),(1579639,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w370BasePrime2 | exact w370BasePrime19 | exact w370BasePrime1619 | exact w370BasePrime1579639
  · decide +kernel
theorem w370PrimeP : w370P.Prime := w370BasePrime97182550559
theorem w370PrimeQ : w370Q.Prime :=
  prime_power_pocklington_fast w370P 302 w370Q 2 w370PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w370Window : intervalExcluded (w370N+1) w370U :=
  prime_power_adjacent_window w370P 301 w370Q w370N w370U 16 2
    w370PrimeP w370PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w370Complete : intervalExcluded 2 w370U :=
  intervalExcluded_join _ _ _ _ w369Complete w370Window (by decide +kernel)
theorem gap_at_least_three_w370 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w370U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w370Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w370PrimeQ
#print axioms w370Window
#print axioms gap_at_least_three_w370
end Erdos287
