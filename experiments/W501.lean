module
public import W500
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w501P : Nat := 75619287353
def w501H : Nat := w501P^307
def w501N : Nat := 8*w501H
def w501Q : Nat := w501N+1
def w501U : Nat := 13590*(w501N/5000)
private theorem w501BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w501BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w501BasePrime631 : Nat.Prime 631 := by norm_num
private theorem w501BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w501BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w501BasePrime239 : Nat.Prime 239 := by norm_num
private theorem w501BasePrime2140007 : Nat.Prime 2140007 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,2),(37,1),(239,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w501BasePrime2 | exact w501BasePrime11 | exact w501BasePrime37 | exact w501BasePrime239
  · decide +kernel
private theorem w501BasePrime75619287353 : Nat.Prime 75619287353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(631,1),(2140007,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w501BasePrime2 | exact w501BasePrime7 | exact w501BasePrime631 | exact w501BasePrime2140007
  · decide +kernel
theorem w501PrimeP : w501P.Prime := w501BasePrime75619287353
theorem w501PrimeQ : w501Q.Prime :=
  prime_power_pocklington_fast w501P 307 w501Q 2 w501PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w501Window : intervalExcluded (w501N+1) w501U :=
  prime_power_adjacent_window w501P 306 w501Q w501N w501U 21 2
    w501PrimeP w501PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w501Complete : intervalExcluded 2 w501U :=
  intervalExcluded_join _ _ _ _ w500Complete w501Window (by decide +kernel)
theorem gap_at_least_three_w501 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w501U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w501Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w501PrimeQ
#print axioms w501Window
#print axioms gap_at_least_three_w501
end Erdos287
