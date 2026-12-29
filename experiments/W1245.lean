module
public import W1244
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1245P : Nat := 112194204553
def w1245H : Nat := w1245P^315
def w1245N : Nat := 4*w1245H
def w1245Q : Nat := w1245N+1
def w1245U : Nat := 13590*(w1245N/5000)
private theorem w1245BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1245BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1245BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1245BasePrime408347 : Nat.Prime 408347 := by norm_num
private theorem w1245BasePrime2450083 : Nat.Prime 2450083 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(408347,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1245BasePrime2 | exact w1245BasePrime3 | exact w1245BasePrime408347
  · decide +kernel
private theorem w1245BasePrime29400997 : Nat.Prime 29400997 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(2450083,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1245BasePrime2 | exact w1245BasePrime3 | exact w1245BasePrime2450083
  · decide +kernel
private theorem w1245BasePrime112194204553 : Nat.Prime 112194204553 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(53,1),(29400997,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1245BasePrime2 | exact w1245BasePrime3 | exact w1245BasePrime53 | exact w1245BasePrime29400997
  · decide +kernel
theorem w1245PrimeP : w1245P.Prime := w1245BasePrime112194204553
theorem w1245PrimeQ : w1245Q.Prime :=
  prime_power_pocklington_fast w1245P 315 w1245Q 2 w1245PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1245Window : intervalExcluded (w1245N+1) w1245U :=
  prime_power_adjacent_window w1245P 314 w1245Q w1245N w1245U 10 2
    w1245PrimeP w1245PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1245Complete : intervalExcluded 2 w1245U :=
  intervalExcluded_join _ _ _ _ w1244Complete w1245Window (by decide +kernel)
theorem gap_at_least_three_w1245 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1245U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1245Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1245PrimeQ
#print axioms w1245Window
#print axioms gap_at_least_three_w1245
end Erdos287
