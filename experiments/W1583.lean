module
public import W1582
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1583P : Nat := 145027657114261
def w1583H : Nat := w1583P^250
def w1583N : Nat := 6*w1583H
def w1583Q : Nat := w1583N+1
def w1583U : Nat := 13590*(w1583N/5000)
private theorem w1583BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1583BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1583BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1583BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1583BasePrime179 : Nat.Prime 179 := by norm_num
private theorem w1583BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w1583BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1583BasePrime661 : Nat.Prime 661 := by norm_num
private theorem w1583BasePrime4032101 : Nat.Prime 4032101 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(61,1),(661,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1583BasePrime2 | exact w1583BasePrime5 | exact w1583BasePrime61 | exact w1583BasePrime661
  · decide +kernel
private theorem w1583BasePrime145027657114261 : Nat.Prime 145027657114261 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(17,1),(179,1),(197,1),(4032101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1583BasePrime2 | exact w1583BasePrime3 | exact w1583BasePrime5 | exact w1583BasePrime17 | exact w1583BasePrime179 | exact w1583BasePrime197 | exact w1583BasePrime4032101
  · decide +kernel
theorem w1583PrimeP : w1583P.Prime := w1583BasePrime145027657114261
theorem w1583PrimeQ : w1583Q.Prime :=
  prime_power_pocklington_fast w1583P 250 w1583Q 2 w1583PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1583Window : intervalExcluded (w1583N+1) w1583U :=
  prime_power_adjacent_window w1583P 249 w1583Q w1583N w1583U 16 2
    w1583PrimeP w1583PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1583Complete : intervalExcluded 2 w1583U :=
  intervalExcluded_join _ _ _ _ w1582Complete w1583Window (by decide +kernel)
theorem gap_at_least_three_w1583 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1583U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1583Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1583PrimeQ
#print axioms w1583Window
#print axioms gap_at_least_three_w1583
end Erdos287
