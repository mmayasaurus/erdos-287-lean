module
public import W1202
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1203P : Nat := 783301737467
def w1203H : Nat := w1203P^292
def w1203N : Nat := 10*w1203H
def w1203Q : Nat := w1203N+1
def w1203U : Nat := 13590*(w1203N/5000)
private theorem w1203BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1203BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1203BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1203BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1203BasePrime677 : Nat.Prime 677 := by norm_num
private theorem w1203BasePrime2333 : Nat.Prime 2333 := by norm_num
private theorem w1203BasePrime9476647 : Nat.Prime 9476647 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(677,1),(2333,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1203BasePrime2 | exact w1203BasePrime3 | exact w1203BasePrime677 | exact w1203BasePrime2333
  · decide +kernel
private theorem w1203BasePrime265346117 : Nat.Prime 265346117 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(9476647,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1203BasePrime2 | exact w1203BasePrime7 | exact w1203BasePrime9476647
  · decide +kernel
private theorem w1203BasePrime9552460213 : Nat.Prime 9552460213 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(265346117,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1203BasePrime2 | exact w1203BasePrime3 | exact w1203BasePrime265346117
  · decide +kernel
private theorem w1203BasePrime783301737467 : Nat.Prime 783301737467 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(41,1),(9552460213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1203BasePrime2 | exact w1203BasePrime41 | exact w1203BasePrime9552460213
  · decide +kernel
theorem w1203PrimeP : w1203P.Prime := w1203BasePrime783301737467
theorem w1203PrimeQ : w1203Q.Prime :=
  prime_power_pocklington_fast w1203P 292 w1203Q 2 w1203PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1203Window : intervalExcluded (w1203N+1) w1203U :=
  prime_power_adjacent_window w1203P 291 w1203Q w1203N w1203U 27 2
    w1203PrimeP w1203PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1203Complete : intervalExcluded 2 w1203U :=
  intervalExcluded_join _ _ _ _ w1202Complete w1203Window (by decide +kernel)
theorem gap_at_least_three_w1203 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1203U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1203Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1203PrimeQ
#print axioms w1203Window
#print axioms gap_at_least_three_w1203
end Erdos287
