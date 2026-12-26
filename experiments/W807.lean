module
public import W806
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w807P : Nat := 17051310853
def w807H : Nat := w807P^332
def w807N : Nat := 6*w807H
def w807Q : Nat := w807N+1
def w807U : Nat := 13590*(w807N/5000)
private theorem w807BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w807BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w807BasePrime5039 : Nat.Prime 5039 := by norm_num
private theorem w807BasePrime281989 : Nat.Prime 281989 := by norm_num
private theorem w807BasePrime17051310853 : Nat.Prime 17051310853 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5039,1),(281989,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w807BasePrime2 | exact w807BasePrime3 | exact w807BasePrime5039 | exact w807BasePrime281989
  · decide +kernel
theorem w807PrimeP : w807P.Prime := w807BasePrime17051310853
theorem w807PrimeQ : w807Q.Prime :=
  prime_power_pocklington_fast w807P 332 w807Q 2 w807PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w807Window : intervalExcluded (w807N+1) w807U :=
  prime_power_adjacent_window w807P 331 w807Q w807N w807U 16 2
    w807PrimeP w807PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w807Complete : intervalExcluded 2 w807U :=
  intervalExcluded_join _ _ _ _ w806Complete w807Window (by decide +kernel)
theorem gap_at_least_three_w807 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w807U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w807Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w807PrimeQ
#print axioms w807Window
#print axioms gap_at_least_three_w807
end Erdos287
