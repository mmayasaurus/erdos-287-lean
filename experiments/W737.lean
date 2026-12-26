module
public import W736
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w737P : Nat := 1482858491
def w737H : Nat := w737P^369
def w737N : Nat := 2*w737H
def w737Q : Nat := w737N+1
def w737U : Nat := 13590*(w737N/5000)
private theorem w737BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w737BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w737BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w737BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w737BasePrime119489 : Nat.Prime 119489 := by norm_num
private theorem w737BasePrime1482858491 : Nat.Prime 1482858491 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(17,1),(73,1),(119489,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w737BasePrime2 | exact w737BasePrime5 | exact w737BasePrime17 | exact w737BasePrime73 | exact w737BasePrime119489
  · decide +kernel
theorem w737PrimeP : w737P.Prime := w737BasePrime1482858491
theorem w737PrimeQ : w737Q.Prime :=
  prime_power_pocklington_fast w737P 369 w737Q 2 w737PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w737Window : intervalExcluded (w737N+1) w737U :=
  prime_power_adjacent_window w737P 368 w737Q w737N w737U 5 2
    w737PrimeP w737PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w737Complete : intervalExcluded 2 w737U :=
  intervalExcluded_join _ _ _ _ w736Complete w737Window (by decide +kernel)
theorem gap_at_least_three_w737 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w737U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w737Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w737PrimeQ
#print axioms w737Window
#print axioms gap_at_least_three_w737
end Erdos287
