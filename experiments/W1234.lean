module
public import W1233
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1234P : Nat := 678476092037
def w1234H : Nat := w1234P^294
def w1234N : Nat := 10*w1234H
def w1234Q : Nat := w1234N+1
def w1234U : Nat := 13590*(w1234N/5000)
private theorem w1234BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1234BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1234BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1234BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1234BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1234BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w1234BasePrime307 : Nat.Prime 307 := by norm_num
private theorem w1234BasePrime588954941 : Nat.Prime 588954941 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(7,1),(71,1),(193,1),(307,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1234BasePrime2 | exact w1234BasePrime5 | exact w1234BasePrime7 | exact w1234BasePrime71 | exact w1234BasePrime193 | exact w1234BasePrime307
  · decide +kernel
private theorem w1234BasePrime169619023009 : Nat.Prime 169619023009 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,5),(3,2),(588954941,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1234BasePrime2 | exact w1234BasePrime3 | exact w1234BasePrime588954941
  · decide +kernel
private theorem w1234BasePrime678476092037 : Nat.Prime 678476092037 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(169619023009,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1234BasePrime2 | exact w1234BasePrime169619023009
  · decide +kernel
theorem w1234PrimeP : w1234P.Prime := w1234BasePrime678476092037
theorem w1234PrimeQ : w1234Q.Prime :=
  prime_power_pocklington_fast w1234P 294 w1234Q 2 w1234PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1234Window : intervalExcluded (w1234N+1) w1234U :=
  prime_power_adjacent_window w1234P 293 w1234Q w1234N w1234U 27 2
    w1234PrimeP w1234PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1234Complete : intervalExcluded 2 w1234U :=
  intervalExcluded_join _ _ _ _ w1233Complete w1234Window (by decide +kernel)
theorem gap_at_least_three_w1234 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1234U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1234Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1234PrimeQ
#print axioms w1234Window
#print axioms gap_at_least_three_w1234
end Erdos287
