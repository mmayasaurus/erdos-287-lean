module
public import W262
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w263P : Nat := 1806869807747
def w263H : Nat := w263P^269
def w263N : Nat := 6*w263H
def w263Q : Nat := w263N+1
def w263U : Nat := 13590*(w263N/5000)
private theorem w263BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w263BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w263BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w263BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w263BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w263BasePrime133039 : Nat.Prime 133039 := by norm_num
private theorem w263BasePrime19157617 : Nat.Prime 19157617 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,4),(3,2),(133039,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w263BasePrime2 | exact w263BasePrime3 | exact w263BasePrime133039
  · decide +kernel
private theorem w263BasePrime651358979 : Nat.Prime 651358979 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(19157617,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w263BasePrime2 | exact w263BasePrime17 | exact w263BasePrime19157617
  · decide +kernel
private theorem w263BasePrime1806869807747 : Nat.Prime 1806869807747 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(73,1),(651358979,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w263BasePrime2 | exact w263BasePrime19 | exact w263BasePrime73 | exact w263BasePrime651358979
  · decide +kernel
theorem w263PrimeP : w263P.Prime := w263BasePrime1806869807747
theorem w263PrimeQ : w263Q.Prime :=
  prime_power_pocklington_fast w263P 269 w263Q 2 w263PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w263Window : intervalExcluded (w263N+1) w263U :=
  prime_power_adjacent_window w263P 268 w263Q w263N w263U 16 2
    w263PrimeP w263PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w263Complete : intervalExcluded 2 w263U :=
  intervalExcluded_join _ _ _ _ w262Complete w263Window (by decide +kernel)
theorem gap_at_least_three_w263 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w263U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w263Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w263PrimeQ
#print axioms w263Window
#print axioms gap_at_least_three_w263
end Erdos287
