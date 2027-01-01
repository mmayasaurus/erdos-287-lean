module
public import W1762
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1763P : Nat := 296157439
def w1763H : Nat := w1763P^422
def w1763N : Nat := 6*w1763H
def w1763Q : Nat := w1763N+1
def w1763U : Nat := 13590*(w1763N/5000)
private theorem w1763BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1763BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1763BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1763BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1763BasePrime641 : Nat.Prime 641 := by norm_num
private theorem w1763BasePrime5484397 : Nat.Prime 5484397 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,2),(3,1),(23,1),(31,1),(641,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1763BasePrime2 | exact w1763BasePrime3 | exact w1763BasePrime23 | exact w1763BasePrime31 | exact w1763BasePrime641
  · decide +kernel
private theorem w1763BasePrime296157439 : Nat.Prime 296157439 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(5484397,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1763BasePrime2 | exact w1763BasePrime3 | exact w1763BasePrime5484397
  · decide +kernel
theorem w1763PrimeP : w1763P.Prime := w1763BasePrime296157439
theorem w1763PrimeQ : w1763Q.Prime :=
  prime_power_pocklington_fast w1763P 422 w1763Q 2 w1763PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1763Window : intervalExcluded (w1763N+1) w1763U :=
  prime_power_adjacent_window w1763P 421 w1763Q w1763N w1763U 16 2
    w1763PrimeP w1763PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1763Complete : intervalExcluded 2 w1763U :=
  intervalExcluded_join _ _ _ _ w1762Complete w1763Window (by decide +kernel)
theorem gap_at_least_three_w1763 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1763U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1763Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1763PrimeQ
#print axioms w1763Window
#print axioms gap_at_least_three_w1763
end Erdos287
