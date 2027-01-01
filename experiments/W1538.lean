module
public import W1537
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1538P : Nat := 15583283
def w1538H : Nat := w1538P^491
def w1538N : Nat := 6*w1538H
def w1538Q : Nat := w1538N+1
def w1538U : Nat := 13590*(w1538N/5000)
private theorem w1538BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1538BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1538BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1538BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1538BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1538BasePrime15583283 : Nat.Prime 15583283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,1),(13,1),(23,2),(103,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1538BasePrime2 | exact w1538BasePrime11 | exact w1538BasePrime13 | exact w1538BasePrime23 | exact w1538BasePrime103
  · decide +kernel
theorem w1538PrimeP : w1538P.Prime := w1538BasePrime15583283
theorem w1538PrimeQ : w1538Q.Prime :=
  prime_power_pocklington_fast w1538P 491 w1538Q 2 w1538PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1538Window : intervalExcluded (w1538N+1) w1538U :=
  prime_power_adjacent_window w1538P 490 w1538Q w1538N w1538U 16 2
    w1538PrimeP w1538PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1538Complete : intervalExcluded 2 w1538U :=
  intervalExcluded_join _ _ _ _ w1537Complete w1538Window (by decide +kernel)
theorem gap_at_least_three_w1538 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1538U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1538Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1538PrimeQ
#print axioms w1538Window
#print axioms gap_at_least_three_w1538
end Erdos287
