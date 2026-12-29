module
public import W1297
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1298P : Nat := 1795036003
def w1298H : Nat := w1298P^377
def w1298N : Nat := 4*w1298H
def w1298Q : Nat := w1298N+1
def w1298U : Nat := 13590*(w1298N/5000)
private theorem w1298BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1298BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1298BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1298BasePrime1187 : Nat.Prime 1187 := by norm_num
private theorem w1298BasePrime2447 : Nat.Prime 2447 := by norm_num
private theorem w1298BasePrime1795036003 : Nat.Prime 1795036003 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(103,1),(1187,1),(2447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1298BasePrime2 | exact w1298BasePrime3 | exact w1298BasePrime103 | exact w1298BasePrime1187 | exact w1298BasePrime2447
  · decide +kernel
theorem w1298PrimeP : w1298P.Prime := w1298BasePrime1795036003
theorem w1298PrimeQ : w1298Q.Prime :=
  prime_power_pocklington_fast w1298P 377 w1298Q 2 w1298PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1298Window : intervalExcluded (w1298N+1) w1298U :=
  prime_power_adjacent_window w1298P 376 w1298Q w1298N w1298U 10 2
    w1298PrimeP w1298PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1298Complete : intervalExcluded 2 w1298U :=
  intervalExcluded_join _ _ _ _ w1297Complete w1298Window (by decide +kernel)
theorem gap_at_least_three_w1298 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1298U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1298Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1298PrimeQ
#print axioms w1298Window
#print axioms gap_at_least_three_w1298
end Erdos287
