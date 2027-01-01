module
public import W1551
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1552P : Nat := 34383409
def w1552H : Nat := w1552P^469
def w1552N : Nat := 4*w1552H
def w1552Q : Nat := w1552N+1
def w1552U : Nat := 13590*(w1552N/5000)
private theorem w1552BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1552BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1552BasePrime716321 : Nat.Prime 716321 := by norm_num
private theorem w1552BasePrime34383409 : Nat.Prime 34383409 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=26) (factorization:=[(2,4),(3,1),(716321,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1552BasePrime2 | exact w1552BasePrime3 | exact w1552BasePrime716321
  · decide +kernel
theorem w1552PrimeP : w1552P.Prime := w1552BasePrime34383409
theorem w1552PrimeQ : w1552Q.Prime :=
  prime_power_pocklington_fast w1552P 469 w1552Q 2 w1552PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1552Window : intervalExcluded (w1552N+1) w1552U :=
  prime_power_adjacent_window w1552P 468 w1552Q w1552N w1552U 10 2
    w1552PrimeP w1552PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1552Complete : intervalExcluded 2 w1552U :=
  intervalExcluded_join _ _ _ _ w1551Complete w1552Window (by decide +kernel)
theorem gap_at_least_three_w1552 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1552U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1552Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1552PrimeQ
#print axioms w1552Window
#print axioms gap_at_least_three_w1552
end Erdos287
