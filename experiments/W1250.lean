module
public import W1249
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1250P : Nat := 85339511
def w1250H : Nat := w1250P^439
def w1250N : Nat := 2*w1250H
def w1250Q : Nat := w1250N+1
def w1250U : Nat := 13590*(w1250N/5000)
private theorem w1250BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1250BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1250BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1250BasePrime56893 : Nat.Prime 56893 := by norm_num
private theorem w1250BasePrime8533951 : Nat.Prime 8533951 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,1),(3,1),(5,2),(56893,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1250BasePrime2 | exact w1250BasePrime3 | exact w1250BasePrime5 | exact w1250BasePrime56893
  · decide +kernel
private theorem w1250BasePrime85339511 : Nat.Prime 85339511 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(8533951,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1250BasePrime2 | exact w1250BasePrime5 | exact w1250BasePrime8533951
  · decide +kernel
theorem w1250PrimeP : w1250P.Prime := w1250BasePrime85339511
theorem w1250PrimeQ : w1250Q.Prime :=
  prime_power_pocklington_fast w1250P 439 w1250Q 2 w1250PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1250Window : intervalExcluded (w1250N+1) w1250U :=
  prime_power_adjacent_window w1250P 438 w1250Q w1250N w1250U 5 2
    w1250PrimeP w1250PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1250Complete : intervalExcluded 2 w1250U :=
  intervalExcluded_join _ _ _ _ w1249Complete w1250Window (by decide +kernel)
theorem gap_at_least_three_w1250 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1250U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1250Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1250PrimeQ
#print axioms w1250Window
#print axioms gap_at_least_three_w1250
end Erdos287
