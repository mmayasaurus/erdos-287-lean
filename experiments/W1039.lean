module
public import W1038
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1039P : Nat := 75331363
def w1039H : Nat := w1039P^437
def w1039N : Nat := 4*w1039H
def w1039Q : Nat := w1039N+1
def w1039U : Nat := 13590*(w1039N/5000)
private theorem w1039BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1039BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1039BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w1039BasePrime75181 : Nat.Prime 75181 := by norm_num
private theorem w1039BasePrime75331363 : Nat.Prime 75331363 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(167,1),(75181,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1039BasePrime2 | exact w1039BasePrime3 | exact w1039BasePrime167 | exact w1039BasePrime75181
  · decide +kernel
theorem w1039PrimeP : w1039P.Prime := w1039BasePrime75331363
theorem w1039PrimeQ : w1039Q.Prime :=
  prime_power_pocklington_fast w1039P 437 w1039Q 2 w1039PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1039Window : intervalExcluded (w1039N+1) w1039U :=
  prime_power_adjacent_window w1039P 436 w1039Q w1039N w1039U 10 2
    w1039PrimeP w1039PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1039Complete : intervalExcluded 2 w1039U :=
  intervalExcluded_join _ _ _ _ w1038Complete w1039Window (by decide +kernel)
theorem gap_at_least_three_w1039 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1039U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1039Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1039PrimeQ
#print axioms w1039Window
#print axioms gap_at_least_three_w1039
end Erdos287
