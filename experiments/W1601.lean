module
public import W1600
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1601P : Nat := 3179467
def w1601H : Nat := w1601P^545
def w1601N : Nat := 4*w1601H
def w1601Q : Nat := w1601N+1
def w1601U : Nat := 13590*(w1601N/5000)
private theorem w1601BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1601BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1601BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1601BasePrime607 : Nat.Prime 607 := by norm_num
private theorem w1601BasePrime3179467 : Nat.Prime 3179467 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(97,1),(607,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1601BasePrime2 | exact w1601BasePrime3 | exact w1601BasePrime97 | exact w1601BasePrime607
  · decide +kernel
theorem w1601PrimeP : w1601P.Prime := w1601BasePrime3179467
theorem w1601PrimeQ : w1601Q.Prime :=
  prime_power_pocklington_fast w1601P 545 w1601Q 2 w1601PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1601Window : intervalExcluded (w1601N+1) w1601U :=
  prime_power_adjacent_window w1601P 544 w1601Q w1601N w1601U 10 2
    w1601PrimeP w1601PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1601Complete : intervalExcluded 2 w1601U :=
  intervalExcluded_join _ _ _ _ w1600Complete w1601Window (by decide +kernel)
theorem gap_at_least_three_w1601 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1601U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1601Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1601PrimeQ
#print axioms w1601Window
#print axioms gap_at_least_three_w1601
end Erdos287
