module
public import W673
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w674P : Nat := 8898312851
def w674H : Nat := w674P^339
def w674N : Nat := 2*w674H
def w674Q : Nat := w674N+1
def w674U : Nat := 13590*(w674N/5000)
private theorem w674BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w674BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w674BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w674BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w674BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w674BasePrime11551 : Nat.Prime 11551 := by norm_num
private theorem w674BasePrime8898312851 : Nat.Prime 8898312851 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,2),(7,1),(31,1),(71,1),(11551,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w674BasePrime2 | exact w674BasePrime5 | exact w674BasePrime7 | exact w674BasePrime31 | exact w674BasePrime71 | exact w674BasePrime11551
  · decide +kernel
theorem w674PrimeP : w674P.Prime := w674BasePrime8898312851
theorem w674PrimeQ : w674Q.Prime :=
  prime_power_pocklington_fast w674P 339 w674Q 2 w674PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w674Window : intervalExcluded (w674N+1) w674U :=
  prime_power_adjacent_window w674P 338 w674Q w674N w674U 5 2
    w674PrimeP w674PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w674Complete : intervalExcluded 2 w674U :=
  intervalExcluded_join _ _ _ _ w673Complete w674Window (by decide +kernel)
theorem gap_at_least_three_w674 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w674U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w674Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w674PrimeQ
#print axioms w674Window
#print axioms gap_at_least_three_w674
end Erdos287
