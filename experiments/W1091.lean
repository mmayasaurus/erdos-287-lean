module
public import W1090
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1091P : Nat := 208849255163
def w1091H : Nat := w1091P^305
def w1091N : Nat := 6*w1091H
def w1091Q : Nat := w1091N+1
def w1091U : Nat := 13590*(w1091N/5000)
private theorem w1091BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1091BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1091BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1091BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1091BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w1091BasePrime1447 : Nat.Prime 1447 := by norm_num
private theorem w1091BasePrime640641887 : Nat.Prime 640641887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(19,1),(61,1),(191,1),(1447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1091BasePrime2 | exact w1091BasePrime19 | exact w1091BasePrime61 | exact w1091BasePrime191 | exact w1091BasePrime1447
  · decide +kernel
private theorem w1091BasePrime208849255163 : Nat.Prime 208849255163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(163,1),(640641887,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1091BasePrime2 | exact w1091BasePrime163 | exact w1091BasePrime640641887
  · decide +kernel
theorem w1091PrimeP : w1091P.Prime := w1091BasePrime208849255163
theorem w1091PrimeQ : w1091Q.Prime :=
  prime_power_pocklington_fast w1091P 305 w1091Q 2 w1091PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1091Window : intervalExcluded (w1091N+1) w1091U :=
  prime_power_adjacent_window w1091P 304 w1091Q w1091N w1091U 16 2
    w1091PrimeP w1091PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1091Complete : intervalExcluded 2 w1091U :=
  intervalExcluded_join _ _ _ _ w1090Complete w1091Window (by decide +kernel)
theorem gap_at_least_three_w1091 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1091U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1091Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1091PrimeQ
#print axioms w1091Window
#print axioms gap_at_least_three_w1091
end Erdos287
