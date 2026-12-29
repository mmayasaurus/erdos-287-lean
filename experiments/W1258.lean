module
public import W1257
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1258P : Nat := 459433327
def w1258H : Nat := w1258P^402
def w1258N : Nat := 4*w1258H
def w1258Q : Nat := w1258N+1
def w1258U : Nat := 13590*(w1258N/5000)
private theorem w1258BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1258BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1258BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1258BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1258BasePrime13159 : Nat.Prime 13159 := by norm_num
private theorem w1258BasePrime459433327 : Nat.Prime 459433327 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(11,1),(23,2),(13159,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1258BasePrime2 | exact w1258BasePrime3 | exact w1258BasePrime11 | exact w1258BasePrime23 | exact w1258BasePrime13159
  · decide +kernel
theorem w1258PrimeP : w1258P.Prime := w1258BasePrime459433327
theorem w1258PrimeQ : w1258Q.Prime :=
  prime_power_pocklington_fast w1258P 402 w1258Q 2 w1258PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1258Window : intervalExcluded (w1258N+1) w1258U :=
  prime_power_adjacent_window w1258P 401 w1258Q w1258N w1258U 10 2
    w1258PrimeP w1258PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1258Complete : intervalExcluded 2 w1258U :=
  intervalExcluded_join _ _ _ _ w1257Complete w1258Window (by decide +kernel)
theorem gap_at_least_three_w1258 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1258U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1258Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1258PrimeQ
#print axioms w1258Window
#print axioms gap_at_least_three_w1258
end Erdos287
