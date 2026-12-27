module
public import W1042
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1043P : Nat := 3411853
def w1043H : Nat := w1043P^527
def w1043N : Nat := 4*w1043H
def w1043Q : Nat := w1043N+1
def w1043U : Nat := 13590*(w1043N/5000)
private theorem w1043BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1043BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1043BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1043BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1043BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1043BasePrime3411853 : Nat.Prime 3411853 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(59,1),(61,1),(79,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1043BasePrime2 | exact w1043BasePrime3 | exact w1043BasePrime59 | exact w1043BasePrime61 | exact w1043BasePrime79
  · decide +kernel
theorem w1043PrimeP : w1043P.Prime := w1043BasePrime3411853
theorem w1043PrimeQ : w1043Q.Prime :=
  prime_power_pocklington_fast w1043P 527 w1043Q 2 w1043PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1043Window : intervalExcluded (w1043N+1) w1043U :=
  prime_power_adjacent_window w1043P 526 w1043Q w1043N w1043U 10 2
    w1043PrimeP w1043PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1043Complete : intervalExcluded 2 w1043U :=
  intervalExcluded_join _ _ _ _ w1042Complete w1043Window (by decide +kernel)
theorem gap_at_least_three_w1043 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1043U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1043Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1043PrimeQ
#print axioms w1043Window
#print axioms gap_at_least_three_w1043
end Erdos287
