module
public import W427
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w428P : Nat := 1497107
def w428H : Nat := w428P^539
def w428N : Nat := 4*w428H
def w428Q : Nat := w428N-1
def w428U : Nat := 13590*(w428Q/5000)
private theorem w428BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w428BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w428BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w428BasePrime811 : Nat.Prime 811 := by norm_num
private theorem w428BasePrime1497107 : Nat.Prime 1497107 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(13,1),(71,1),(811,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w428BasePrime2 | exact w428BasePrime13 | exact w428BasePrime71 | exact w428BasePrime811
  · decide +kernel
theorem w428PrimeP : w428P.Prime := w428BasePrime1497107
theorem w428PrimeQ : w428Q.Prime :=
  companion_pair_pocklington w428P 539 w428Q w428N 4 11060 w428PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w428Window : intervalExcluded (w428Q+1) w428U :=
  prime_power_adjacent_window_both w428Q 0 w428P 538 w428Q w428U 2 10
    w428PrimeQ w428PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w428Complete : intervalExcluded 2 w428U :=
  intervalExcluded_join _ _ _ _ w427Complete w428Window (by decide +kernel)
theorem gap_at_least_three_w428 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w428U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w428Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w428PrimeQ
#print axioms w428Window
#print axioms gap_at_least_three_w428
end Erdos287
