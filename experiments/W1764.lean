module
public import W1763
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1764P : Nat := 11033652361
def w1764H : Nat := w1764P^356
def w1764N : Nat := 6*w1764H
def w1764Q : Nat := w1764N+1
def w1764U : Nat := 13590*(w1764N/5000)
private theorem w1764BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1764BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1764BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1764BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1764BasePrime277 : Nat.Prime 277 := by norm_num
private theorem w1764BasePrime6263 : Nat.Prime 6263 := by norm_num
private theorem w1764BasePrime11033652361 : Nat.Prime 11033652361 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,3),(3,1),(5,1),(53,1),(277,1),(6263,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1764BasePrime2 | exact w1764BasePrime3 | exact w1764BasePrime5 | exact w1764BasePrime53 | exact w1764BasePrime277 | exact w1764BasePrime6263
  · decide +kernel
theorem w1764PrimeP : w1764P.Prime := w1764BasePrime11033652361
theorem w1764PrimeQ : w1764Q.Prime :=
  prime_power_pocklington_fast w1764P 356 w1764Q 2 w1764PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1764Window : intervalExcluded (w1764N+1) w1764U :=
  prime_power_adjacent_window w1764P 355 w1764Q w1764N w1764U 16 2
    w1764PrimeP w1764PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1764Complete : intervalExcluded 2 w1764U :=
  intervalExcluded_join _ _ _ _ w1763Complete w1764Window (by decide +kernel)
theorem gap_at_least_three_w1764 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1764U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1764Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1764PrimeQ
#print axioms w1764Window
#print axioms gap_at_least_three_w1764
end Erdos287
