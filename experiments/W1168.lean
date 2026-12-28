module
public import W1167
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1168P : Nat := 2944943534723
def w1168H : Nat := w1168P^278
def w1168N : Nat := 10*w1168H
def w1168Q : Nat := w1168N+1
def w1168U : Nat := 13590*(w1168N/5000)
private theorem w1168BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1168BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1168BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1168BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1168BasePrime179 : Nat.Prime 179 := by norm_num
private theorem w1168BasePrime327433 : Nat.Prime 327433 := by norm_num
private theorem w1168BasePrime2944943534723 : Nat.Prime 2944943534723 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(37,1),(97,1),(179,1),(327433,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1168BasePrime2 | exact w1168BasePrime7 | exact w1168BasePrime37 | exact w1168BasePrime97 | exact w1168BasePrime179 | exact w1168BasePrime327433
  · decide +kernel
theorem w1168PrimeP : w1168P.Prime := w1168BasePrime2944943534723
theorem w1168PrimeQ : w1168Q.Prime :=
  prime_power_pocklington_fast w1168P 278 w1168Q 2 w1168PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1168Window : intervalExcluded (w1168N+1) w1168U :=
  prime_power_adjacent_window w1168P 277 w1168Q w1168N w1168U 27 2
    w1168PrimeP w1168PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1168Complete : intervalExcluded 2 w1168U :=
  intervalExcluded_join _ _ _ _ w1167Complete w1168Window (by decide +kernel)
theorem gap_at_least_three_w1168 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1168U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1168Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1168PrimeQ
#print axioms w1168Window
#print axioms gap_at_least_three_w1168
end Erdos287
