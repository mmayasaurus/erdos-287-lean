module
public import W1115
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1116P : Nat := 88497587
def w1116H : Nat := w1116P^435
def w1116N : Nat := 2*w1116H
def w1116Q : Nat := w1116N+1
def w1116U : Nat := 13590*(w1116N/5000)
private theorem w1116BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1116BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1116BasePrime613 : Nat.Prime 613 := by norm_num
private theorem w1116BasePrime1289 : Nat.Prime 1289 := by norm_num
private theorem w1116BasePrime44248793 : Nat.Prime 44248793 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(613,1),(1289,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1116BasePrime2 | exact w1116BasePrime7 | exact w1116BasePrime613 | exact w1116BasePrime1289
  · decide +kernel
private theorem w1116BasePrime88497587 : Nat.Prime 88497587 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(44248793,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1116BasePrime2 | exact w1116BasePrime44248793
  · decide +kernel
theorem w1116PrimeP : w1116P.Prime := w1116BasePrime88497587
theorem w1116PrimeQ : w1116Q.Prime :=
  prime_power_pocklington_fast w1116P 435 w1116Q 2 w1116PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1116Window : intervalExcluded (w1116N+1) w1116U :=
  prime_power_adjacent_window w1116P 434 w1116Q w1116N w1116U 5 2
    w1116PrimeP w1116PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1116Complete : intervalExcluded 2 w1116U :=
  intervalExcluded_join _ _ _ _ w1115Complete w1116Window (by decide +kernel)
theorem gap_at_least_three_w1116 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1116U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1116Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1116PrimeQ
#print axioms w1116Window
#print axioms gap_at_least_three_w1116
end Erdos287
