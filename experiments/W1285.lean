module
public import W1284
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1285P : Nat := 60658357
def w1285H : Nat := w1285P^448
def w1285N : Nat := 6*w1285H
def w1285Q : Nat := w1285N+1
def w1285U : Nat := 13590*(w1285N/5000)
private theorem w1285BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1285BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1285BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1285BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w1285BasePrime2381 : Nat.Prime 2381 := by norm_num
private theorem w1285BasePrime60658357 : Nat.Prime 60658357 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(193,1),(2381,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1285BasePrime2 | exact w1285BasePrime3 | exact w1285BasePrime11 | exact w1285BasePrime193 | exact w1285BasePrime2381
  · decide +kernel
theorem w1285PrimeP : w1285P.Prime := w1285BasePrime60658357
theorem w1285PrimeQ : w1285Q.Prime :=
  prime_power_pocklington_fast w1285P 448 w1285Q 2 w1285PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1285Window : intervalExcluded (w1285N+1) w1285U :=
  prime_power_adjacent_window w1285P 447 w1285Q w1285N w1285U 16 2
    w1285PrimeP w1285PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1285Complete : intervalExcluded 2 w1285U :=
  intervalExcluded_join _ _ _ _ w1284Complete w1285Window (by decide +kernel)
theorem gap_at_least_three_w1285 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1285U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1285Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1285PrimeQ
#print axioms w1285Window
#print axioms gap_at_least_three_w1285
end Erdos287
