module
public import W829
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w830P : Nat := 67911216551
def w830H : Nat := w830P^314
def w830N : Nat := 6*w830H
def w830Q : Nat := w830N+1
def w830U : Nat := 13590*(w830N/5000)
private theorem w830BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w830BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w830BasePrime491 : Nat.Prime 491 := by norm_num
private theorem w830BasePrime1217 : Nat.Prime 1217 := by norm_num
private theorem w830BasePrime2273 : Nat.Prime 2273 := by norm_num
private theorem w830BasePrime67911216551 : Nat.Prime 67911216551 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(5,2),(491,1),(1217,1),(2273,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w830BasePrime2 | exact w830BasePrime5 | exact w830BasePrime491 | exact w830BasePrime1217 | exact w830BasePrime2273
  · decide +kernel
theorem w830PrimeP : w830P.Prime := w830BasePrime67911216551
theorem w830PrimeQ : w830Q.Prime :=
  prime_power_pocklington_fast w830P 314 w830Q 2 w830PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w830Window : intervalExcluded (w830N+1) w830U :=
  prime_power_adjacent_window w830P 313 w830Q w830N w830U 16 2
    w830PrimeP w830PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w830Complete : intervalExcluded 2 w830U :=
  intervalExcluded_join _ _ _ _ w829Complete w830Window (by decide +kernel)
theorem gap_at_least_three_w830 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w830U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w830Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w830PrimeQ
#print axioms w830Window
#print axioms gap_at_least_three_w830
end Erdos287
