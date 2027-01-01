module
public import W1507
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1508P : Nat := 183062597951
def w1508H : Nat := w1508P^313
def w1508N : Nat := 2*w1508H
def w1508Q : Nat := w1508N+1
def w1508U : Nat := 13590*(w1508N/5000)
private theorem w1508BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1508BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1508BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1508BasePrime1361 : Nat.Prime 1361 := by norm_num
private theorem w1508BasePrime37889 : Nat.Prime 37889 := by norm_num
private theorem w1508BasePrime183062597951 : Nat.Prime 183062597951 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,2),(71,1),(1361,1),(37889,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1508BasePrime2 | exact w1508BasePrime5 | exact w1508BasePrime71 | exact w1508BasePrime1361 | exact w1508BasePrime37889
  · decide +kernel
theorem w1508PrimeP : w1508P.Prime := w1508BasePrime183062597951
theorem w1508PrimeQ : w1508Q.Prime :=
  prime_power_pocklington_fast w1508P 313 w1508Q 2 w1508PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1508Window : intervalExcluded (w1508N+1) w1508U :=
  prime_power_adjacent_window w1508P 312 w1508Q w1508N w1508U 5 2
    w1508PrimeP w1508PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1508Complete : intervalExcluded 2 w1508U :=
  intervalExcluded_join _ _ _ _ w1507Complete w1508Window (by decide +kernel)
theorem gap_at_least_three_w1508 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1508U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1508Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1508PrimeQ
#print axioms w1508Window
#print axioms gap_at_least_three_w1508
end Erdos287
