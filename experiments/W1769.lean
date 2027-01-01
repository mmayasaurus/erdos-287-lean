module
public import W1768
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1769P : Nat := 93107001000427
def w1769H : Nat := w1769P^256
def w1769N : Nat := 10*w1769H
def w1769Q : Nat := w1769N+1
def w1769U : Nat := 13590*(w1769N/5000)
private theorem w1769BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1769BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1769BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1769BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1769BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1769BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1769BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1769BasePrime36559 : Nat.Prime 36559 := by norm_num
private theorem w1769BasePrime230248583 : Nat.Prime 230248583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(47,1),(67,1),(36559,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1769BasePrime2 | exact w1769BasePrime47 | exact w1769BasePrime67 | exact w1769BasePrime36559
  · decide +kernel
private theorem w1769BasePrime76442529557 : Nat.Prime 76442529557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(83,1),(230248583,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1769BasePrime2 | exact w1769BasePrime83 | exact w1769BasePrime230248583
  · decide +kernel
private theorem w1769BasePrime93107001000427 : Nat.Prime 93107001000427 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(29,1),(76442529557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1769BasePrime2 | exact w1769BasePrime3 | exact w1769BasePrime7 | exact w1769BasePrime29 | exact w1769BasePrime76442529557
  · decide +kernel
theorem w1769PrimeP : w1769P.Prime := w1769BasePrime93107001000427
theorem w1769PrimeQ : w1769Q.Prime :=
  prime_power_pocklington_fast w1769P 256 w1769Q 2 w1769PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1769Window : intervalExcluded (w1769N+1) w1769U :=
  prime_power_adjacent_window w1769P 255 w1769Q w1769N w1769U 27 2
    w1769PrimeP w1769PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1769Complete : intervalExcluded 2 w1769U :=
  intervalExcluded_join _ _ _ _ w1768Complete w1769Window (by decide +kernel)
theorem gap_at_least_three_w1769 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1769U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1769Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1769PrimeQ
#print axioms w1769Window
#print axioms gap_at_least_three_w1769
end Erdos287
