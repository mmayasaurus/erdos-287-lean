module
public import W1359
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1360P : Nat := 9386347
def w1360H : Nat := w1360P^502
def w1360N : Nat := 4*w1360H
def w1360Q : Nat := w1360N+1
def w1360U : Nat := 13590*(w1360N/5000)
private theorem w1360BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1360BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1360BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1360BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1360BasePrime4001 : Nat.Prime 4001 := by norm_num
private theorem w1360BasePrime9386347 : Nat.Prime 9386347 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(17,1),(23,1),(4001,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1360BasePrime2 | exact w1360BasePrime3 | exact w1360BasePrime17 | exact w1360BasePrime23 | exact w1360BasePrime4001
  · decide +kernel
theorem w1360PrimeP : w1360P.Prime := w1360BasePrime9386347
theorem w1360PrimeQ : w1360Q.Prime :=
  prime_power_pocklington_fast w1360P 502 w1360Q 2 w1360PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1360Window : intervalExcluded (w1360N+1) w1360U :=
  prime_power_adjacent_window w1360P 501 w1360Q w1360N w1360U 10 2
    w1360PrimeP w1360PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1360Complete : intervalExcluded 2 w1360U :=
  intervalExcluded_join _ _ _ _ w1359Complete w1360Window (by decide +kernel)
theorem gap_at_least_three_w1360 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1360U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1360Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1360PrimeQ
#print axioms w1360Window
#print axioms gap_at_least_three_w1360
end Erdos287
