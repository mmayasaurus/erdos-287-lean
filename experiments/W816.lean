module
public import W815
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w816P : Nat := 3984061
def w816H : Nat := w816P^515
def w816N : Nat := 2*w816H
def w816Q : Nat := w816N-1
def w816U : Nat := 13590*(w816Q/5000)
private theorem w816BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w816BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w816BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w816BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w816BasePrime2887 : Nat.Prime 2887 := by norm_num
private theorem w816BasePrime3984061 : Nat.Prime 3984061 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(23,1),(2887,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w816BasePrime2 | exact w816BasePrime3 | exact w816BasePrime5 | exact w816BasePrime23 | exact w816BasePrime2887
  · decide +kernel
theorem w816PrimeP : w816P.Prime := w816BasePrime3984061
theorem w816PrimeQ : w816Q.Prime :=
  companion_pair_pocklington w816P 515 w816Q w816N 5 11294 w816PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w816Window : intervalExcluded (w816Q+1) w816U :=
  prime_power_adjacent_window_both w816Q 0 w816P 514 w816Q w816U 2 5
    w816PrimeQ w816PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w816Complete : intervalExcluded 2 w816U :=
  intervalExcluded_join _ _ _ _ w815Complete w816Window (by decide +kernel)
theorem gap_at_least_three_w816 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w816U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w816Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w816PrimeQ
#print axioms w816Window
#print axioms gap_at_least_three_w816
end Erdos287
