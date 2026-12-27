module
public import W1034
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1035P : Nat := 18752506847
def w1035H : Nat := w1035P^335
def w1035N : Nat := 2*w1035H
def w1035Q : Nat := w1035N+1
def w1035U : Nat := 13590*(w1035N/5000)
private theorem w1035BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1035BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1035BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w1035BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1035BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1035BasePrime1667 : Nat.Prime 1667 := by norm_num
private theorem w1035BasePrime1183571 : Nat.Prime 1183571 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(71,1),(1667,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1035BasePrime2 | exact w1035BasePrime5 | exact w1035BasePrime71 | exact w1035BasePrime1667
  · decide +kernel
private theorem w1035BasePrime2367143 : Nat.Prime 2367143 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1183571,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1035BasePrime2 | exact w1035BasePrime1183571
  · decide +kernel
private theorem w1035BasePrime18752506847 : Nat.Prime 18752506847 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(17,1),(233,1),(2367143,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1035BasePrime2 | exact w1035BasePrime17 | exact w1035BasePrime233 | exact w1035BasePrime2367143
  · decide +kernel
theorem w1035PrimeP : w1035P.Prime := w1035BasePrime18752506847
theorem w1035PrimeQ : w1035Q.Prime :=
  prime_power_pocklington_fast w1035P 335 w1035Q 2 w1035PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1035Window : intervalExcluded (w1035N+1) w1035U :=
  prime_power_adjacent_window w1035P 334 w1035Q w1035N w1035U 5 2
    w1035PrimeP w1035PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1035Complete : intervalExcluded 2 w1035U :=
  intervalExcluded_join _ _ _ _ w1034Complete w1035Window (by decide +kernel)
theorem gap_at_least_three_w1035 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1035U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1035Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1035PrimeQ
#print axioms w1035Window
#print axioms gap_at_least_three_w1035
end Erdos287
