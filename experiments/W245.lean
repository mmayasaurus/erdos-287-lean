module
public import W244
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w245P : Nat := 1678797203
def w245H : Nat := w245P^357
def w245N : Nat := 2*w245H
def w245Q : Nat := w245N+1
def w245U : Nat := 13590*(w245N/5000)
private theorem w245BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w245BasePrime1399 : Nat.Prime 1399 := by norm_num
private theorem w245BasePrime599999 : Nat.Prime 599999 := by norm_num
private theorem w245BasePrime1678797203 : Nat.Prime 1678797203 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1399,1),(599999,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w245BasePrime2 | exact w245BasePrime1399 | exact w245BasePrime599999
  · decide +kernel
theorem w245PrimeP : w245P.Prime := w245BasePrime1678797203
theorem w245PrimeQ : w245Q.Prime :=
  prime_power_pocklington_fast w245P 357 w245Q 2 w245PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w245Window : intervalExcluded (w245N+1) w245U :=
  prime_power_adjacent_window w245P 356 w245Q w245N w245U 5 2
    w245PrimeP w245PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w245Complete : intervalExcluded 2 w245U :=
  intervalExcluded_join _ _ _ _ w244Complete w245Window (by decide +kernel)
theorem gap_at_least_three_w245 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w245U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w245Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w245PrimeQ
#print axioms w245Window
#print axioms gap_at_least_three_w245
end Erdos287
