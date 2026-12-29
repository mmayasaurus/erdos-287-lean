module
public import W1263
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1264P : Nat := 20174374637
def w1264H : Nat := w1264P^338
def w1264N : Nat := 4*w1264H
def w1264Q : Nat := w1264N+1
def w1264U : Nat := 13590*(w1264N/5000)
private theorem w1264BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1264BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1264BasePrime4733 : Nat.Prime 4733 := by norm_num
private theorem w1264BasePrime81971 : Nat.Prime 81971 := by norm_num
private theorem w1264BasePrime20174374637 : Nat.Prime 20174374637 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(4733,1),(81971,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1264BasePrime2 | exact w1264BasePrime13 | exact w1264BasePrime4733 | exact w1264BasePrime81971
  · decide +kernel
theorem w1264PrimeP : w1264P.Prime := w1264BasePrime20174374637
theorem w1264PrimeQ : w1264Q.Prime :=
  prime_power_pocklington_fast w1264P 338 w1264Q 2 w1264PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1264Window : intervalExcluded (w1264N+1) w1264U :=
  prime_power_adjacent_window w1264P 337 w1264Q w1264N w1264U 10 2
    w1264PrimeP w1264PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1264Complete : intervalExcluded 2 w1264U :=
  intervalExcluded_join _ _ _ _ w1263Complete w1264Window (by decide +kernel)
theorem gap_at_least_three_w1264 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1264U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1264Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1264PrimeQ
#print axioms w1264Window
#print axioms gap_at_least_three_w1264
end Erdos287
