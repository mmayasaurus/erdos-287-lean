module
public import W876
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w877P : Nat := 217290877
def w877H : Nat := w877P^409
def w877N : Nat := 4*w877H
def w877Q : Nat := w877N+1
def w877U : Nat := 13590*(w877N/5000)
private theorem w877BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w877BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w877BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w877BasePrime274357 : Nat.Prime 274357 := by norm_num
private theorem w877BasePrime1646143 : Nat.Prime 1646143 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(274357,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w877BasePrime2 | exact w877BasePrime3 | exact w877BasePrime274357
  · decide +kernel
private theorem w877BasePrime217290877 : Nat.Prime 217290877 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(1646143,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w877BasePrime2 | exact w877BasePrime3 | exact w877BasePrime11 | exact w877BasePrime1646143
  · decide +kernel
theorem w877PrimeP : w877P.Prime := w877BasePrime217290877
theorem w877PrimeQ : w877Q.Prime :=
  prime_power_pocklington_fast w877P 409 w877Q 2 w877PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w877Window : intervalExcluded (w877N+1) w877U :=
  prime_power_adjacent_window w877P 408 w877Q w877N w877U 10 2
    w877PrimeP w877PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w877Complete : intervalExcluded 2 w877U :=
  intervalExcluded_join _ _ _ _ w876Complete w877Window (by decide +kernel)
theorem gap_at_least_three_w877 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w877U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w877Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w877PrimeQ
#print axioms w877Window
#print axioms gap_at_least_three_w877
end Erdos287
