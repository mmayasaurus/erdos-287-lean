module
public import W1457
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1458P : Nat := 5804831
def w1458H : Nat := w1458P^520
def w1458N : Nat := 6*w1458H
def w1458Q : Nat := w1458N+1
def w1458U : Nat := 13590*(w1458N/5000)
private theorem w1458BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1458BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1458BasePrime199 : Nat.Prime 199 := by norm_num
private theorem w1458BasePrime2917 : Nat.Prime 2917 := by norm_num
private theorem w1458BasePrime5804831 : Nat.Prime 5804831 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(199,1),(2917,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1458BasePrime2 | exact w1458BasePrime5 | exact w1458BasePrime199 | exact w1458BasePrime2917
  · decide +kernel
theorem w1458PrimeP : w1458P.Prime := w1458BasePrime5804831
theorem w1458PrimeQ : w1458Q.Prime :=
  prime_power_pocklington_fast w1458P 520 w1458Q 2 w1458PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1458Window : intervalExcluded (w1458N+1) w1458U :=
  prime_power_adjacent_window w1458P 519 w1458Q w1458N w1458U 16 2
    w1458PrimeP w1458PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1458Complete : intervalExcluded 2 w1458U :=
  intervalExcluded_join _ _ _ _ w1457Complete w1458Window (by decide +kernel)
theorem gap_at_least_three_w1458 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1458U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1458Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1458PrimeQ
#print axioms w1458Window
#print axioms gap_at_least_three_w1458
end Erdos287
