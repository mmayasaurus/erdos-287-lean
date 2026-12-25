module
public import W379
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w380P : Nat := 3768937466621
def w380H : Nat := w380P^264
def w380N : Nat := 10*w380H
def w380Q : Nat := w380N+1
def w380U : Nat := 13590*(w380N/5000)
private theorem w380BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w380BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w380BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w380BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w380BasePrime97327 : Nat.Prime 97327 := by norm_num
private theorem w380BasePrime2270444257 : Nat.Prime 2270444257 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,6),(97327,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w380BasePrime2 | exact w380BasePrime3 | exact w380BasePrime97327
  · decide +kernel
private theorem w380BasePrime3768937466621 : Nat.Prime 3768937466621 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(83,1),(2270444257,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w380BasePrime2 | exact w380BasePrime5 | exact w380BasePrime83 | exact w380BasePrime2270444257
  · decide +kernel
theorem w380PrimeP : w380P.Prime := w380BasePrime3768937466621
theorem w380PrimeQ : w380Q.Prime :=
  prime_power_pocklington_fast w380P 264 w380Q 2 w380PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w380Window : intervalExcluded (w380N+1) w380U :=
  prime_power_adjacent_window w380P 263 w380Q w380N w380U 27 2
    w380PrimeP w380PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w380Complete : intervalExcluded 2 w380U :=
  intervalExcluded_join _ _ _ _ w379Complete w380Window (by decide +kernel)
theorem gap_at_least_three_w380 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w380U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w380Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w380PrimeQ
#print axioms w380Window
#print axioms gap_at_least_three_w380
end Erdos287
