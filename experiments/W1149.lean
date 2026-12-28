module
public import W1148
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1149P : Nat := 80911097
def w1149H : Nat := w1149P^438
def w1149N : Nat := 4*w1149H
def w1149Q : Nat := w1149N+1
def w1149U : Nat := 13590*(w1149N/5000)
private theorem w1149BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1149BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1149BasePrime613 : Nat.Prime 613 := by norm_num
private theorem w1149BasePrime2357 : Nat.Prime 2357 := by norm_num
private theorem w1149BasePrime80911097 : Nat.Prime 80911097 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(613,1),(2357,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1149BasePrime2 | exact w1149BasePrime7 | exact w1149BasePrime613 | exact w1149BasePrime2357
  · decide +kernel
theorem w1149PrimeP : w1149P.Prime := w1149BasePrime80911097
theorem w1149PrimeQ : w1149Q.Prime :=
  prime_power_pocklington_fast w1149P 438 w1149Q 2 w1149PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1149Window : intervalExcluded (w1149N+1) w1149U :=
  prime_power_adjacent_window w1149P 437 w1149Q w1149N w1149U 10 2
    w1149PrimeP w1149PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1149Complete : intervalExcluded 2 w1149U :=
  intervalExcluded_join _ _ _ _ w1148Complete w1149Window (by decide +kernel)
theorem gap_at_least_three_w1149 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1149U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1149Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1149PrimeQ
#print axioms w1149Window
#print axioms gap_at_least_three_w1149
end Erdos287
