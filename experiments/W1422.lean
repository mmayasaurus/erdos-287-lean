module
public import W1421
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1422P : Nat := 19974083257
def w1422H : Nat := w1422P^341
def w1422N : Nat := 6*w1422H
def w1422Q : Nat := w1422N+1
def w1422U : Nat := 13590*(w1422N/5000)
private theorem w1422BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1422BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1422BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1422BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1422BasePrime127081 : Nat.Prime 127081 := by norm_num
private theorem w1422BasePrime19974083257 : Nat.Prime 19974083257 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(37,1),(59,1),(127081,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1422BasePrime2 | exact w1422BasePrime3 | exact w1422BasePrime37 | exact w1422BasePrime59 | exact w1422BasePrime127081
  · decide +kernel
theorem w1422PrimeP : w1422P.Prime := w1422BasePrime19974083257
theorem w1422PrimeQ : w1422Q.Prime :=
  prime_power_pocklington_fast w1422P 341 w1422Q 2 w1422PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1422Window : intervalExcluded (w1422N+1) w1422U :=
  prime_power_adjacent_window w1422P 340 w1422Q w1422N w1422U 16 2
    w1422PrimeP w1422PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1422Complete : intervalExcluded 2 w1422U :=
  intervalExcluded_join _ _ _ _ w1421Complete w1422Window (by decide +kernel)
theorem gap_at_least_three_w1422 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1422U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1422Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1422PrimeQ
#print axioms w1422Window
#print axioms gap_at_least_three_w1422
end Erdos287
