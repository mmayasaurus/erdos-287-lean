module
public import W1121
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1122P : Nat := 2598347
def w1122H : Nat := w1122P^539
def w1122N : Nat := 6*w1122H
def w1122Q : Nat := w1122N+1
def w1122U : Nat := 13590*(w1122N/5000)
private theorem w1122BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1122BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1122BasePrime46399 : Nat.Prime 46399 := by norm_num
private theorem w1122BasePrime1299173 : Nat.Prime 1299173 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(46399,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1122BasePrime2 | exact w1122BasePrime7 | exact w1122BasePrime46399
  · decide +kernel
private theorem w1122BasePrime2598347 : Nat.Prime 2598347 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1299173,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1122BasePrime2 | exact w1122BasePrime1299173
  · decide +kernel
theorem w1122PrimeP : w1122P.Prime := w1122BasePrime2598347
theorem w1122PrimeQ : w1122Q.Prime :=
  prime_power_pocklington_fast w1122P 539 w1122Q 2 w1122PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1122Window : intervalExcluded (w1122N+1) w1122U :=
  prime_power_adjacent_window w1122P 538 w1122Q w1122N w1122U 16 2
    w1122PrimeP w1122PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1122Complete : intervalExcluded 2 w1122U :=
  intervalExcluded_join _ _ _ _ w1121Complete w1122Window (by decide +kernel)
theorem gap_at_least_three_w1122 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1122U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1122Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1122PrimeQ
#print axioms w1122Window
#print axioms gap_at_least_three_w1122
end Erdos287
