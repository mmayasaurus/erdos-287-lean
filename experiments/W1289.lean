module
public import W1288
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1289P : Nat := 100361812757
def w1289H : Nat := w1289P^317
def w1289N : Nat := 6*w1289H
def w1289Q : Nat := w1289N+1
def w1289U : Nat := 13590*(w1289N/5000)
private theorem w1289BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1289BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1289BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w1289BasePrime281 : Nat.Prime 281 := by norm_num
private theorem w1289BasePrime13807 : Nat.Prime 13807 := by norm_num
private theorem w1289BasePrime100361812757 : Nat.Prime 100361812757 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(29,1),(223,1),(281,1),(13807,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1289BasePrime2 | exact w1289BasePrime29 | exact w1289BasePrime223 | exact w1289BasePrime281 | exact w1289BasePrime13807
  · decide +kernel
theorem w1289PrimeP : w1289P.Prime := w1289BasePrime100361812757
theorem w1289PrimeQ : w1289Q.Prime :=
  prime_power_pocklington_fast w1289P 317 w1289Q 2 w1289PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1289Window : intervalExcluded (w1289N+1) w1289U :=
  prime_power_adjacent_window w1289P 316 w1289Q w1289N w1289U 16 2
    w1289PrimeP w1289PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1289Complete : intervalExcluded 2 w1289U :=
  intervalExcluded_join _ _ _ _ w1288Complete w1289Window (by decide +kernel)
theorem gap_at_least_three_w1289 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1289U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1289Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1289PrimeQ
#print axioms w1289Window
#print axioms gap_at_least_three_w1289
end Erdos287
