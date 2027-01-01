module
public import W1731
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1732P : Nat := 77987020143103
def w1732H : Nat := w1732P^257
def w1732N : Nat := 4*w1732H
def w1732Q : Nat := w1732N+1
def w1732U : Nat := 13590*(w1732N/5000)
private theorem w1732BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1732BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1732BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1732BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1732BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1732BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1732BasePrime2269 : Nat.Prime 2269 := by norm_num
private theorem w1732BasePrime40897 : Nat.Prime 40897 := by norm_num
private theorem w1732BasePrime1856833812931 : Nat.Prime 1856833812931 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(23,1),(29,1),(2269,1),(40897,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1732BasePrime2 | exact w1732BasePrime3 | exact w1732BasePrime5 | exact w1732BasePrime23 | exact w1732BasePrime29 | exact w1732BasePrime2269 | exact w1732BasePrime40897
  · decide +kernel
private theorem w1732BasePrime77987020143103 : Nat.Prime 77987020143103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(1856833812931,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1732BasePrime2 | exact w1732BasePrime3 | exact w1732BasePrime7 | exact w1732BasePrime1856833812931
  · decide +kernel
theorem w1732PrimeP : w1732P.Prime := w1732BasePrime77987020143103
theorem w1732PrimeQ : w1732Q.Prime :=
  prime_power_pocklington_fast w1732P 257 w1732Q 2 w1732PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1732Window : intervalExcluded (w1732N+1) w1732U :=
  prime_power_adjacent_window w1732P 256 w1732Q w1732N w1732U 10 2
    w1732PrimeP w1732PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1732Complete : intervalExcluded 2 w1732U :=
  intervalExcluded_join _ _ _ _ w1731Complete w1732Window (by decide +kernel)
theorem gap_at_least_three_w1732 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1732U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1732Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1732PrimeQ
#print axioms w1732Window
#print axioms gap_at_least_three_w1732
end Erdos287
