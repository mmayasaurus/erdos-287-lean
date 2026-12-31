module
public import W1452
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1453P : Nat := 14804566288027
def w1453H : Nat := w1453P^267
def w1453N : Nat := 6*w1453H
def w1453Q : Nat := w1453N+1
def w1453U : Nat := 13590*(w1453N/5000)
private theorem w1453BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1453BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1453BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1453BasePrime231589 : Nat.Prime 231589 := by norm_num
private theorem w1453BasePrime367391 : Nat.Prime 367391 := by norm_num
private theorem w1453BasePrime14804566288027 : Nat.Prime 14804566288027 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(29,1),(231589,1),(367391,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1453BasePrime2 | exact w1453BasePrime3 | exact w1453BasePrime29 | exact w1453BasePrime231589 | exact w1453BasePrime367391
  · decide +kernel
theorem w1453PrimeP : w1453P.Prime := w1453BasePrime14804566288027
theorem w1453PrimeQ : w1453Q.Prime :=
  prime_power_pocklington_fast w1453P 267 w1453Q 2 w1453PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1453Window : intervalExcluded (w1453N+1) w1453U :=
  prime_power_adjacent_window w1453P 266 w1453Q w1453N w1453U 16 2
    w1453PrimeP w1453PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1453Complete : intervalExcluded 2 w1453U :=
  intervalExcluded_join _ _ _ _ w1452Complete w1453Window (by decide +kernel)
theorem gap_at_least_three_w1453 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1453U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1453Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1453PrimeQ
#print axioms w1453Window
#print axioms gap_at_least_three_w1453
end Erdos287
