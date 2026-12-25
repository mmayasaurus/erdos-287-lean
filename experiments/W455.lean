module
public import W454
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w455P : Nat := 197623528763
def w455H : Nat := w455P^295
def w455N : Nat := 8*w455H
def w455Q : Nat := w455N+1
def w455U : Nat := 13590*(w455N/5000)
private theorem w455BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w455BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w455BasePrime5231 : Nat.Prime 5231 := by norm_num
private theorem w455BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w455BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w455BasePrime6133 : Nat.Prime 6133 := by norm_num
private theorem w455BasePrime1717241 : Nat.Prime 1717241 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(5,1),(7,1),(6133,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w455BasePrime2 | exact w455BasePrime5 | exact w455BasePrime7 | exact w455BasePrime6133
  · decide +kernel
private theorem w455BasePrime197623528763 : Nat.Prime 197623528763 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,1),(5231,1),(1717241,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w455BasePrime2 | exact w455BasePrime11 | exact w455BasePrime5231 | exact w455BasePrime1717241
  · decide +kernel
theorem w455PrimeP : w455P.Prime := w455BasePrime197623528763
theorem w455PrimeQ : w455Q.Prime :=
  prime_power_pocklington_fast w455P 295 w455Q 2 w455PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w455Window : intervalExcluded (w455N+1) w455U :=
  prime_power_adjacent_window w455P 294 w455Q w455N w455U 21 2
    w455PrimeP w455PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w455Complete : intervalExcluded 2 w455U :=
  intervalExcluded_join _ _ _ _ w454Complete w455Window (by decide +kernel)
theorem gap_at_least_three_w455 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w455U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w455Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w455PrimeQ
#print axioms w455Window
#print axioms gap_at_least_three_w455
end Erdos287
