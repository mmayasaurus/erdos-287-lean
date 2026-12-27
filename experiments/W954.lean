module
public import W953
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w954P : Nat := 1813826933
def w954H : Nat := w954P^370
def w954N : Nat := 4*w954H
def w954Q : Nat := w954N+1
def w954U : Nat := 13590*(w954N/5000)
private theorem w954BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w954BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w954BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w954BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w954BasePrime15361 : Nat.Prime 15361 := by norm_num
private theorem w954BasePrime37788061 : Nat.Prime 37788061 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(41,1),(15361,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w954BasePrime2 | exact w954BasePrime3 | exact w954BasePrime5 | exact w954BasePrime41 | exact w954BasePrime15361
  · decide +kernel
private theorem w954BasePrime453456733 : Nat.Prime 453456733 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(37788061,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w954BasePrime2 | exact w954BasePrime3 | exact w954BasePrime37788061
  · decide +kernel
private theorem w954BasePrime1813826933 : Nat.Prime 1813826933 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(453456733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w954BasePrime2 | exact w954BasePrime453456733
  · decide +kernel
theorem w954PrimeP : w954P.Prime := w954BasePrime1813826933
theorem w954PrimeQ : w954Q.Prime :=
  prime_power_pocklington_fast w954P 370 w954Q 2 w954PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w954Window : intervalExcluded (w954N+1) w954U :=
  prime_power_adjacent_window w954P 369 w954Q w954N w954U 10 2
    w954PrimeP w954PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w954Complete : intervalExcluded 2 w954U :=
  intervalExcluded_join _ _ _ _ w953Complete w954Window (by decide +kernel)
theorem gap_at_least_three_w954 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w954U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w954Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w954PrimeQ
#print axioms w954Window
#print axioms gap_at_least_three_w954
end Erdos287
