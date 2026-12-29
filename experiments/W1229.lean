module
public import W1228
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1229P : Nat := 469237930687
def w1229H : Nat := w1229P^298
def w1229N : Nat := 6*w1229H
def w1229Q : Nat := w1229N-1
def w1229U : Nat := 13590*(w1229Q/5000)
private theorem w1229BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1229BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1229BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1229BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1229BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1229BasePrime389 : Nat.Prime 389 := by norm_num
private theorem w1229BasePrime3169 : Nat.Prime 3169 := by norm_num
private theorem w1229BasePrime469237930687 : Nat.Prime 469237930687 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(7,1),(19,1),(53,1),(389,1),(3169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1229BasePrime2 | exact w1229BasePrime3 | exact w1229BasePrime7 | exact w1229BasePrime19 | exact w1229BasePrime53 | exact w1229BasePrime389 | exact w1229BasePrime3169
  · decide +kernel
theorem w1229PrimeP : w1229P.Prime := w1229BasePrime469237930687
theorem w1229PrimeQ : w1229Q.Prime :=
  companion_pair_pocklington w1229P 298 w1229Q w1229N 3 11558 w1229PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1229Window : intervalExcluded (w1229Q+1) w1229U :=
  prime_power_adjacent_window_both w1229Q 0 w1229P 297 w1229Q w1229U 2 16
    w1229PrimeQ w1229PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1229Complete : intervalExcluded 2 w1229U :=
  intervalExcluded_join _ _ _ _ w1228Complete w1229Window (by decide +kernel)
theorem gap_at_least_three_w1229 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1229U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1229Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1229PrimeQ
#print axioms w1229Window
#print axioms gap_at_least_three_w1229
end Erdos287
