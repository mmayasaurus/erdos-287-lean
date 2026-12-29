module
public import W1314
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1315P : Nat := 81335033167
def w1315H : Nat := w1315P^320
def w1315N : Nat := 6*w1315H
def w1315Q : Nat := w1315N+1
def w1315U : Nat := 13590*(w1315N/5000)
private theorem w1315BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1315BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1315BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1315BasePrime1801 : Nat.Prime 1801 := by norm_num
private theorem w1315BasePrime188171 : Nat.Prime 188171 := by norm_num
private theorem w1315BasePrime677791943 : Nat.Prime 677791943 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1801,1),(188171,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1315BasePrime2 | exact w1315BasePrime1801 | exact w1315BasePrime188171
  · decide +kernel
private theorem w1315BasePrime13555838861 : Nat.Prime 13555838861 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(5,1),(677791943,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1315BasePrime2 | exact w1315BasePrime5 | exact w1315BasePrime677791943
  · decide +kernel
private theorem w1315BasePrime81335033167 : Nat.Prime 81335033167 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13555838861,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1315BasePrime2 | exact w1315BasePrime3 | exact w1315BasePrime13555838861
  · decide +kernel
theorem w1315PrimeP : w1315P.Prime := w1315BasePrime81335033167
theorem w1315PrimeQ : w1315Q.Prime :=
  prime_power_pocklington_fast w1315P 320 w1315Q 2 w1315PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1315Window : intervalExcluded (w1315N+1) w1315U :=
  prime_power_adjacent_window w1315P 319 w1315Q w1315N w1315U 16 2
    w1315PrimeP w1315PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1315Complete : intervalExcluded 2 w1315U :=
  intervalExcluded_join _ _ _ _ w1314Complete w1315Window (by decide +kernel)
theorem gap_at_least_three_w1315 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1315U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1315Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1315PrimeQ
#print axioms w1315Window
#print axioms gap_at_least_three_w1315
end Erdos287
