module
public import W1500
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1501P : Nat := 1562298917843
def w1501H : Nat := w1501P^289
def w1501N : Nat := 2*w1501H
def w1501Q : Nat := w1501N+1
def w1501U : Nat := 13590*(w1501N/5000)
private theorem w1501BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1501BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1501BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1501BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1501BasePrime293 : Nat.Prime 293 := by norm_num
private theorem w1501BasePrime9871 : Nat.Prime 9871 := by norm_num
private theorem w1501BasePrime5784407 : Nat.Prime 5784407 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(293,1),(9871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1501BasePrime2 | exact w1501BasePrime293 | exact w1501BasePrime9871
  · decide +kernel
private theorem w1501BasePrime60088419917 : Nat.Prime 60088419917 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(7,2),(53,1),(5784407,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1501BasePrime2 | exact w1501BasePrime7 | exact w1501BasePrime53 | exact w1501BasePrime5784407
  · decide +kernel
private theorem w1501BasePrime1562298917843 : Nat.Prime 1562298917843 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(60088419917,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1501BasePrime2 | exact w1501BasePrime13 | exact w1501BasePrime60088419917
  · decide +kernel
theorem w1501PrimeP : w1501P.Prime := w1501BasePrime1562298917843
theorem w1501PrimeQ : w1501Q.Prime :=
  prime_power_pocklington_fast w1501P 289 w1501Q 2 w1501PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1501Window : intervalExcluded (w1501N+1) w1501U :=
  prime_power_adjacent_window w1501P 288 w1501Q w1501N w1501U 5 2
    w1501PrimeP w1501PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1501Complete : intervalExcluded 2 w1501U :=
  intervalExcluded_join _ _ _ _ w1500Complete w1501Window (by decide +kernel)
theorem gap_at_least_three_w1501 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1501U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1501Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1501PrimeQ
#print axioms w1501Window
#print axioms gap_at_least_three_w1501
end Erdos287
