module
public import W1549
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1550P : Nat := 195501082391
def w1550H : Nat := w1550P^313
def w1550N : Nat := 6*w1550H
def w1550Q : Nat := w1550N+1
def w1550U : Nat := 13590*(w1550N/5000)
private theorem w1550BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1550BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1550BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1550BasePrime9257 : Nat.Prime 9257 := by norm_num
private theorem w1550BasePrime124231 : Nat.Prime 124231 := by norm_num
private theorem w1550BasePrime195501082391 : Nat.Prime 195501082391 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=47) (factorization:=[(2,1),(5,1),(17,1),(9257,1),(124231,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1550BasePrime2 | exact w1550BasePrime5 | exact w1550BasePrime17 | exact w1550BasePrime9257 | exact w1550BasePrime124231
  · decide +kernel
theorem w1550PrimeP : w1550P.Prime := w1550BasePrime195501082391
theorem w1550PrimeQ : w1550Q.Prime :=
  prime_power_pocklington_fast w1550P 313 w1550Q 2 w1550PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1550Window : intervalExcluded (w1550N+1) w1550U :=
  prime_power_adjacent_window w1550P 312 w1550Q w1550N w1550U 16 2
    w1550PrimeP w1550PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1550Complete : intervalExcluded 2 w1550U :=
  intervalExcluded_join _ _ _ _ w1549Complete w1550Window (by decide +kernel)
theorem gap_at_least_three_w1550 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1550U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1550Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1550PrimeQ
#print axioms w1550Window
#print axioms gap_at_least_three_w1550
end Erdos287
