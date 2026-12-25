module
public import W510
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w511P : Nat := 40876151
def w511H : Nat := w511P^439
def w511N : Nat := 2*w511H
def w511Q : Nat := w511N+1
def w511U : Nat := 13590*(w511N/5000)
private theorem w511BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w511BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w511BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w511BasePrime116789 : Nat.Prime 116789 := by norm_num
private theorem w511BasePrime40876151 : Nat.Prime 40876151 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,2),(7,1),(116789,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w511BasePrime2 | exact w511BasePrime5 | exact w511BasePrime7 | exact w511BasePrime116789
  · decide +kernel
theorem w511PrimeP : w511P.Prime := w511BasePrime40876151
theorem w511PrimeQ : w511Q.Prime :=
  prime_power_pocklington_fast w511P 439 w511Q 2 w511PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w511Window : intervalExcluded (w511N+1) w511U :=
  prime_power_adjacent_window w511P 438 w511Q w511N w511U 5 2
    w511PrimeP w511PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w511Complete : intervalExcluded 2 w511U :=
  intervalExcluded_join _ _ _ _ w510Complete w511Window (by decide +kernel)
theorem gap_at_least_three_w511 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w511U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w511Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w511PrimeQ
#print axioms w511Window
#print axioms gap_at_least_three_w511
end Erdos287
