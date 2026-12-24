module
public import W251
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w252P : Nat := 13704044021
def w252H : Nat := w252P^325
def w252N : Nat := 8*w252H
def w252Q : Nat := w252N+1
def w252U : Nat := 13590*(w252N/5000)
private theorem w252BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w252BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w252BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w252BasePrime148957 : Nat.Prime 148957 := by norm_num
private theorem w252BasePrime685202201 : Nat.Prime 685202201 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,2),(23,1),(148957,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w252BasePrime2 | exact w252BasePrime5 | exact w252BasePrime23 | exact w252BasePrime148957
  · decide +kernel
private theorem w252BasePrime13704044021 : Nat.Prime 13704044021 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(685202201,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w252BasePrime2 | exact w252BasePrime5 | exact w252BasePrime685202201
  · decide +kernel
theorem w252PrimeP : w252P.Prime := w252BasePrime13704044021
theorem w252PrimeQ : w252Q.Prime :=
  prime_power_pocklington_fast w252P 325 w252Q 2 w252PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w252Window : intervalExcluded (w252N+1) w252U :=
  prime_power_adjacent_window w252P 324 w252Q w252N w252U 21 2
    w252PrimeP w252PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w252Complete : intervalExcluded 2 w252U :=
  intervalExcluded_join _ _ _ _ w251Complete w252Window (by decide +kernel)
theorem gap_at_least_three_w252 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w252U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w252Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w252PrimeQ
#print axioms w252Window
#print axioms gap_at_least_three_w252
end Erdos287
