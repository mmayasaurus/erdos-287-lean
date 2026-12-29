module
public import W1304
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1305P : Nat := 30760673
def w1305H : Nat := w1305P^466
def w1305N : Nat := 6*w1305H
def w1305Q : Nat := w1305N-1
def w1305U : Nat := 13590*(w1305Q/5000)
private theorem w1305BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1305BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1305BasePrime8819 : Nat.Prime 8819 := by norm_num
private theorem w1305BasePrime30760673 : Nat.Prime 30760673 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(109,1),(8819,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1305BasePrime2 | exact w1305BasePrime109 | exact w1305BasePrime8819
  · decide +kernel
theorem w1305PrimeP : w1305P.Prime := w1305BasePrime30760673
theorem w1305PrimeQ : w1305Q.Prime :=
  companion_pair_pocklington w1305P 466 w1305Q w1305N 3 11596 w1305PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1305Window : intervalExcluded (w1305Q+1) w1305U :=
  prime_power_adjacent_window_both w1305Q 0 w1305P 465 w1305Q w1305U 2 16
    w1305PrimeQ w1305PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1305Complete : intervalExcluded 2 w1305U :=
  intervalExcluded_join _ _ _ _ w1304Complete w1305Window (by decide +kernel)
theorem gap_at_least_three_w1305 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1305U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1305Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1305PrimeQ
#print axioms w1305Window
#print axioms gap_at_least_three_w1305
end Erdos287
