module
public import W1463
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1464P : Nat := 2275429631
def w1464H : Nat := w1464P^376
def w1464N : Nat := 2*w1464H
def w1464Q : Nat := w1464N-1
def w1464U : Nat := 13590*(w1464Q/5000)
private theorem w1464BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1464BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1464BasePrime443 : Nat.Prime 443 := by norm_num
private theorem w1464BasePrime513641 : Nat.Prime 513641 := by norm_num
private theorem w1464BasePrime2275429631 : Nat.Prime 2275429631 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(443,1),(513641,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1464BasePrime2 | exact w1464BasePrime5 | exact w1464BasePrime443 | exact w1464BasePrime513641
  · decide +kernel
theorem w1464PrimeP : w1464P.Prime := w1464BasePrime2275429631
theorem w1464PrimeQ : w1464Q.Prime :=
  companion_pair_pocklington w1464P 376 w1464Q w1464N 9 11690 w1464PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1464Window : intervalExcluded (w1464Q+1) w1464U :=
  prime_power_adjacent_window_both w1464Q 0 w1464P 375 w1464Q w1464U 2 5
    w1464PrimeQ w1464PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1464Complete : intervalExcluded 2 w1464U :=
  intervalExcluded_join _ _ _ _ w1463Complete w1464Window (by decide +kernel)
theorem gap_at_least_three_w1464 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1464U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1464Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1464PrimeQ
#print axioms w1464Window
#print axioms gap_at_least_three_w1464
end Erdos287
