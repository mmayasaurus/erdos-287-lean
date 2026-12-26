module
public import W708
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w709P : Nat := 4051904063237
def w709H : Nat := w709P^268
def w709N : Nat := 6*w709H
def w709Q : Nat := w709N+1
def w709U : Nat := 13590*(w709N/5000)
private theorem w709BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w709BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w709BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w709BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w709BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w709BasePrime557 : Nat.Prime 557 := by norm_num
private theorem w709BasePrime2165617 : Nat.Prime 2165617 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,5),(557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w709BasePrime2 | exact w709BasePrime3 | exact w709BasePrime557
  · decide +kernel
private theorem w709BasePrime636691399 : Nat.Prime 636691399 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,2),(2165617,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w709BasePrime2 | exact w709BasePrime3 | exact w709BasePrime7 | exact w709BasePrime2165617
  · decide +kernel
private theorem w709BasePrime4051904063237 : Nat.Prime 4051904063237 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(37,1),(43,1),(636691399,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w709BasePrime2 | exact w709BasePrime37 | exact w709BasePrime43 | exact w709BasePrime636691399
  · decide +kernel
theorem w709PrimeP : w709P.Prime := w709BasePrime4051904063237
theorem w709PrimeQ : w709Q.Prime :=
  prime_power_pocklington_fast w709P 268 w709Q 2 w709PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w709Window : intervalExcluded (w709N+1) w709U :=
  prime_power_adjacent_window w709P 267 w709Q w709N w709U 16 2
    w709PrimeP w709PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w709Complete : intervalExcluded 2 w709U :=
  intervalExcluded_join _ _ _ _ w708Complete w709Window (by decide +kernel)
theorem gap_at_least_three_w709 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w709U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w709Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w709PrimeQ
#print axioms w709Window
#print axioms gap_at_least_three_w709
end Erdos287
