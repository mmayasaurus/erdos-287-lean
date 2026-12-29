module
public import W1207
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1208P : Nat := 1550103133
def w1208H : Nat := w1208P^378
def w1208N : Nat := 4*w1208H
def w1208Q : Nat := w1208N+1
def w1208U : Nat := 13590*(w1208N/5000)
private theorem w1208BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1208BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1208BasePrime347 : Nat.Prime 347 := by norm_num
private theorem w1208BasePrime372263 : Nat.Prime 372263 := by norm_num
private theorem w1208BasePrime1550103133 : Nat.Prime 1550103133 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(347,1),(372263,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1208BasePrime2 | exact w1208BasePrime3 | exact w1208BasePrime347 | exact w1208BasePrime372263
  · decide +kernel
theorem w1208PrimeP : w1208P.Prime := w1208BasePrime1550103133
theorem w1208PrimeQ : w1208Q.Prime :=
  prime_power_pocklington_fast w1208P 378 w1208Q 2 w1208PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1208Window : intervalExcluded (w1208N+1) w1208U :=
  prime_power_adjacent_window w1208P 377 w1208Q w1208N w1208U 10 2
    w1208PrimeP w1208PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1208Complete : intervalExcluded 2 w1208U :=
  intervalExcluded_join _ _ _ _ w1207Complete w1208Window (by decide +kernel)
theorem gap_at_least_three_w1208 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1208U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1208Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1208PrimeQ
#print axioms w1208Window
#print axioms gap_at_least_three_w1208
end Erdos287
