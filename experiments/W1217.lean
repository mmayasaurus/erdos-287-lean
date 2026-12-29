module
public import W1216
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1217P : Nat := 2330398702741
def w1217H : Nat := w1217P^281
def w1217N : Nat := 6*w1217H
def w1217Q : Nat := w1217N+1
def w1217U : Nat := 13590*(w1217N/5000)
private theorem w1217BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1217BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1217BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1217BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1217BasePrime2939 : Nat.Prime 2939 := by norm_num
private theorem w1217BasePrime15511 : Nat.Prime 15511 := by norm_num
private theorem w1217BasePrime547041949 : Nat.Prime 547041949 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(2939,1),(15511,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1217BasePrime2 | exact w1217BasePrime3 | exact w1217BasePrime2939 | exact w1217BasePrime15511
  · decide +kernel
private theorem w1217BasePrime2330398702741 : Nat.Prime 2330398702741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(71,1),(547041949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1217BasePrime2 | exact w1217BasePrime3 | exact w1217BasePrime5 | exact w1217BasePrime71 | exact w1217BasePrime547041949
  · decide +kernel
theorem w1217PrimeP : w1217P.Prime := w1217BasePrime2330398702741
theorem w1217PrimeQ : w1217Q.Prime :=
  prime_power_pocklington_fast w1217P 281 w1217Q 2 w1217PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1217Window : intervalExcluded (w1217N+1) w1217U :=
  prime_power_adjacent_window w1217P 280 w1217Q w1217N w1217U 16 2
    w1217PrimeP w1217PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1217Complete : intervalExcluded 2 w1217U :=
  intervalExcluded_join _ _ _ _ w1216Complete w1217Window (by decide +kernel)
theorem gap_at_least_three_w1217 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1217U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1217Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1217PrimeQ
#print axioms w1217Window
#print axioms gap_at_least_three_w1217
end Erdos287
