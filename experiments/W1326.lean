module
public import W1325
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1326P : Nat := 1492321408889
def w1326H : Nat := w1326P^287
def w1326N : Nat := 2*w1326H
def w1326Q : Nat := w1326N+1
def w1326U : Nat := 13590*(w1326N/5000)
private theorem w1326BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1326BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1326BasePrime2341 : Nat.Prime 2341 := by norm_num
private theorem w1326BasePrime18583 : Nat.Prime 18583 := by norm_num
private theorem w1326BasePrime1189313 : Nat.Prime 1189313 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(18583,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1326BasePrime2 | exact w1326BasePrime18583
  · decide +kernel
private theorem w1326BasePrime1492321408889 : Nat.Prime 1492321408889 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(67,1),(2341,1),(1189313,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1326BasePrime2 | exact w1326BasePrime67 | exact w1326BasePrime2341 | exact w1326BasePrime1189313
  · decide +kernel
theorem w1326PrimeP : w1326P.Prime := w1326BasePrime1492321408889
theorem w1326PrimeQ : w1326Q.Prime :=
  prime_power_pocklington_fast w1326P 287 w1326Q 2 w1326PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1326Window : intervalExcluded (w1326N+1) w1326U :=
  prime_power_adjacent_window w1326P 286 w1326Q w1326N w1326U 5 2
    w1326PrimeP w1326PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1326Complete : intervalExcluded 2 w1326U :=
  intervalExcluded_join _ _ _ _ w1325Complete w1326Window (by decide +kernel)
theorem gap_at_least_three_w1326 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1326U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1326Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1326PrimeQ
#print axioms w1326Window
#print axioms gap_at_least_three_w1326
end Erdos287
