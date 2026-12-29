module
public import W1248
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1249P : Nat := 1221183486773
def w1249H : Nat := w1249P^288
def w1249N : Nat := 10*w1249H
def w1249Q : Nat := w1249N+1
def w1249U : Nat := 13590*(w1249N/5000)
private theorem w1249BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1249BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1249BasePrime1987 : Nat.Prime 1987 := by norm_num
private theorem w1249BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1249BasePrime267677 : Nat.Prime 267677 := by norm_num
private theorem w1249BasePrime3747479 : Nat.Prime 3747479 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(267677,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1249BasePrime2 | exact w1249BasePrime7 | exact w1249BasePrime267677
  · decide +kernel
private theorem w1249BasePrime1221183486773 : Nat.Prime 1221183486773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(41,1),(1987,1),(3747479,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1249BasePrime2 | exact w1249BasePrime41 | exact w1249BasePrime1987 | exact w1249BasePrime3747479
  · decide +kernel
theorem w1249PrimeP : w1249P.Prime := w1249BasePrime1221183486773
theorem w1249PrimeQ : w1249Q.Prime :=
  prime_power_pocklington_fast w1249P 288 w1249Q 2 w1249PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1249Window : intervalExcluded (w1249N+1) w1249U :=
  prime_power_adjacent_window w1249P 287 w1249Q w1249N w1249U 27 2
    w1249PrimeP w1249PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1249Complete : intervalExcluded 2 w1249U :=
  intervalExcluded_join _ _ _ _ w1248Complete w1249Window (by decide +kernel)
theorem gap_at_least_three_w1249 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1249U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1249Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1249PrimeQ
#print axioms w1249Window
#print axioms gap_at_least_three_w1249
end Erdos287
