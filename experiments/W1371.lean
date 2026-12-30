module
public import W1370
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1371P : Nat := 6320723
def w1371H : Nat := w1371P^515
def w1371N : Nat := 6*w1371H
def w1371Q : Nat := w1371N+1
def w1371U : Nat := 13590*(w1371N/5000)
private theorem w1371BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1371BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1371BasePrime313 : Nat.Prime 313 := by norm_num
private theorem w1371BasePrime439 : Nat.Prime 439 := by norm_num
private theorem w1371BasePrime6320723 : Nat.Prime 6320723 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(23,1),(313,1),(439,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1371BasePrime2 | exact w1371BasePrime23 | exact w1371BasePrime313 | exact w1371BasePrime439
  · decide +kernel
theorem w1371PrimeP : w1371P.Prime := w1371BasePrime6320723
theorem w1371PrimeQ : w1371Q.Prime :=
  prime_power_pocklington_fast w1371P 515 w1371Q 2 w1371PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1371Window : intervalExcluded (w1371N+1) w1371U :=
  prime_power_adjacent_window w1371P 514 w1371Q w1371N w1371U 16 2
    w1371PrimeP w1371PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1371Complete : intervalExcluded 2 w1371U :=
  intervalExcluded_join _ _ _ _ w1370Complete w1371Window (by decide +kernel)
theorem gap_at_least_three_w1371 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1371U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1371Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1371PrimeQ
#print axioms w1371Window
#print axioms gap_at_least_three_w1371
end Erdos287
