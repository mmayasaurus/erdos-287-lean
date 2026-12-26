module
public import W686
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w687P : Nat := 433942855861
def w687H : Nat := w687P^290
def w687N : Nat := 6*w687H
def w687Q : Nat := w687N+1
def w687U : Nat := 13590*(w687N/5000)
private theorem w687BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w687BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w687BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w687BasePrime1447 : Nat.Prime 1447 := by norm_num
private theorem w687BasePrime499819 : Nat.Prime 499819 := by norm_num
private theorem w687BasePrime7232380931 : Nat.Prime 7232380931 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(1447,1),(499819,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w687BasePrime2 | exact w687BasePrime5 | exact w687BasePrime1447 | exact w687BasePrime499819
  · decide +kernel
private theorem w687BasePrime433942855861 : Nat.Prime 433942855861 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(7232380931,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w687BasePrime2 | exact w687BasePrime3 | exact w687BasePrime5 | exact w687BasePrime7232380931
  · decide +kernel
theorem w687PrimeP : w687P.Prime := w687BasePrime433942855861
theorem w687PrimeQ : w687Q.Prime :=
  prime_power_pocklington_fast w687P 290 w687Q 2 w687PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w687Window : intervalExcluded (w687N+1) w687U :=
  prime_power_adjacent_window w687P 289 w687Q w687N w687U 16 2
    w687PrimeP w687PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w687Complete : intervalExcluded 2 w687U :=
  intervalExcluded_join _ _ _ _ w686Complete w687Window (by decide +kernel)
theorem gap_at_least_three_w687 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w687U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w687Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w687PrimeQ
#print axioms w687Window
#print axioms gap_at_least_three_w687
end Erdos287
