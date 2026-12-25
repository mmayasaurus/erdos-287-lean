module
public import W361
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w362P : Nat := 46108452853
def w362H : Nat := w362P^311
def w362N : Nat := 4*w362H
def w362Q : Nat := w362N+1
def w362U : Nat := 13590*(w362N/5000)
private theorem w362BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w362BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w362BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w362BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w362BasePrime18859 : Nat.Prime 18859 := by norm_num
private theorem w362BasePrime5544547 : Nat.Prime 5544547 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,2),(18859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w362BasePrime2 | exact w362BasePrime3 | exact w362BasePrime7 | exact w362BasePrime18859
  · decide +kernel
private theorem w362BasePrime46108452853 : Nat.Prime 46108452853 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(7,1),(11,1),(5544547,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w362BasePrime2 | exact w362BasePrime3 | exact w362BasePrime7 | exact w362BasePrime11 | exact w362BasePrime5544547
  · decide +kernel
theorem w362PrimeP : w362P.Prime := w362BasePrime46108452853
theorem w362PrimeQ : w362Q.Prime :=
  prime_power_pocklington_fast w362P 311 w362Q 2 w362PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w362Window : intervalExcluded (w362N+1) w362U :=
  prime_power_adjacent_window w362P 310 w362Q w362N w362U 10 2
    w362PrimeP w362PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w362Complete : intervalExcluded 2 w362U :=
  intervalExcluded_join _ _ _ _ w361Complete w362Window (by decide +kernel)
theorem gap_at_least_three_w362 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w362U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w362Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w362PrimeQ
#print axioms w362Window
#print axioms gap_at_least_three_w362
end Erdos287
