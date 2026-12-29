module
public import W1237
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1238P : Nat := 15947818889
def w1238H : Nat := w1238P^341
def w1238N : Nat := 8*w1238H
def w1238Q : Nat := w1238N+1
def w1238U : Nat := 13590*(w1238N/5000)
private theorem w1238BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1238BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1238BasePrime293 : Nat.Prime 293 := by norm_num
private theorem w1238BasePrime70141 : Nat.Prime 70141 := by norm_num
private theorem w1238BasePrime15947818889 : Nat.Prime 15947818889 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(97,1),(293,1),(70141,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1238BasePrime2 | exact w1238BasePrime97 | exact w1238BasePrime293 | exact w1238BasePrime70141
  · decide +kernel
theorem w1238PrimeP : w1238P.Prime := w1238BasePrime15947818889
theorem w1238PrimeQ : w1238Q.Prime :=
  prime_power_pocklington_fast w1238P 341 w1238Q 2 w1238PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1238Window : intervalExcluded (w1238N+1) w1238U :=
  prime_power_adjacent_window w1238P 340 w1238Q w1238N w1238U 21 2
    w1238PrimeP w1238PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1238Complete : intervalExcluded 2 w1238U :=
  intervalExcluded_join _ _ _ _ w1237Complete w1238Window (by decide +kernel)
theorem gap_at_least_three_w1238 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1238U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1238Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1238PrimeQ
#print axioms w1238Window
#print axioms gap_at_least_three_w1238
end Erdos287
