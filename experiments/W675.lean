module
public import W674
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w675P : Nat := 134175193
def w675H : Nat := w675P^415
def w675N : Nat := 2*w675H
def w675Q : Nat := w675N-1
def w675U : Nat := 13590*(w675Q/5000)
private theorem w675BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w675BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w675BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w675BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w675BasePrime7841 : Nat.Prime 7841 := by norm_num
private theorem w675BasePrime134175193 : Nat.Prime 134175193 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(23,1),(31,1),(7841,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w675BasePrime2 | exact w675BasePrime3 | exact w675BasePrime23 | exact w675BasePrime31 | exact w675BasePrime7841
  · decide +kernel
theorem w675PrimeP : w675P.Prime := w675BasePrime134175193
theorem w675PrimeQ : w675Q.Prime :=
  companion_pair_pocklington w675P 415 w675Q w675N 3 11207 w675PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w675Window : intervalExcluded (w675Q+1) w675U :=
  prime_power_adjacent_window_both w675Q 0 w675P 414 w675Q w675U 2 5
    w675PrimeQ w675PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w675Complete : intervalExcluded 2 w675U :=
  intervalExcluded_join _ _ _ _ w674Complete w675Window (by decide +kernel)
theorem gap_at_least_three_w675 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w675U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w675Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w675PrimeQ
#print axioms w675Window
#print axioms gap_at_least_three_w675
end Erdos287
