module
public import W1661
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1662P : Nat := 165301333721
def w1662H : Nat := w1662P^317
def w1662N : Nat := 6*w1662H
def w1662Q : Nat := w1662N+1
def w1662U : Nat := 13590*(w1662N/5000)
private theorem w1662BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1662BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1662BasePrime36229 : Nat.Prime 36229 := by norm_num
private theorem w1662BasePrime114067 : Nat.Prime 114067 := by norm_num
private theorem w1662BasePrime165301333721 : Nat.Prime 165301333721 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(36229,1),(114067,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1662BasePrime2 | exact w1662BasePrime5 | exact w1662BasePrime36229 | exact w1662BasePrime114067
  · decide +kernel
theorem w1662PrimeP : w1662P.Prime := w1662BasePrime165301333721
theorem w1662PrimeQ : w1662Q.Prime :=
  prime_power_pocklington_fast w1662P 317 w1662Q 2 w1662PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1662Window : intervalExcluded (w1662N+1) w1662U :=
  prime_power_adjacent_window w1662P 316 w1662Q w1662N w1662U 16 2
    w1662PrimeP w1662PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1662Complete : intervalExcluded 2 w1662U :=
  intervalExcluded_join _ _ _ _ w1661Complete w1662Window (by decide +kernel)
theorem gap_at_least_three_w1662 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1662U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1662Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1662PrimeQ
#print axioms w1662Window
#print axioms gap_at_least_three_w1662
end Erdos287
