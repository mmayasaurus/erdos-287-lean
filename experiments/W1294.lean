module
public import W1293
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1294P : Nat := 2514427
def w1294H : Nat := w1294P^545
def w1294N : Nat := 4*w1294H
def w1294Q : Nat := w1294N+1
def w1294U : Nat := 13590*(w1294N/5000)
private theorem w1294BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1294BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1294BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1294BasePrime7907 : Nat.Prime 7907 := by norm_num
private theorem w1294BasePrime2514427 : Nat.Prime 2514427 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(53,1),(7907,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1294BasePrime2 | exact w1294BasePrime3 | exact w1294BasePrime53 | exact w1294BasePrime7907
  · decide +kernel
theorem w1294PrimeP : w1294P.Prime := w1294BasePrime2514427
theorem w1294PrimeQ : w1294Q.Prime :=
  prime_power_pocklington_fast w1294P 545 w1294Q 2 w1294PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1294Window : intervalExcluded (w1294N+1) w1294U :=
  prime_power_adjacent_window w1294P 544 w1294Q w1294N w1294U 10 2
    w1294PrimeP w1294PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1294Complete : intervalExcluded 2 w1294U :=
  intervalExcluded_join _ _ _ _ w1293Complete w1294Window (by decide +kernel)
theorem gap_at_least_three_w1294 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1294U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1294Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1294PrimeQ
#print axioms w1294Window
#print axioms gap_at_least_three_w1294
end Erdos287
