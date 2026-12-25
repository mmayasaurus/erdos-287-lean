module
public import W661
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w662P : Nat := 900869606837
def w662H : Nat := w662P^282
def w662N : Nat := 4*w662H
def w662Q : Nat := w662N+1
def w662U : Nat := 13590*(w662N/5000)
private theorem w662BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w662BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w662BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w662BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w662BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w662BasePrime364571 : Nat.Prime 364571 := by norm_num
private theorem w662BasePrime10937131 : Nat.Prime 10937131 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,1),(5,1),(364571,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w662BasePrime2 | exact w662BasePrime3 | exact w662BasePrime5 | exact w662BasePrime364571
  · decide +kernel
private theorem w662BasePrime1443701293 : Nat.Prime 1443701293 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(10937131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w662BasePrime2 | exact w662BasePrime3 | exact w662BasePrime11 | exact w662BasePrime10937131
  · decide +kernel
private theorem w662BasePrime225217401709 : Nat.Prime 225217401709 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(13,1),(1443701293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w662BasePrime2 | exact w662BasePrime3 | exact w662BasePrime13 | exact w662BasePrime1443701293
  · decide +kernel
private theorem w662BasePrime900869606837 : Nat.Prime 900869606837 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(225217401709,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w662BasePrime2 | exact w662BasePrime225217401709
  · decide +kernel
theorem w662PrimeP : w662P.Prime := w662BasePrime900869606837
theorem w662PrimeQ : w662Q.Prime :=
  prime_power_pocklington_fast w662P 282 w662Q 2 w662PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w662Window : intervalExcluded (w662N+1) w662U :=
  prime_power_adjacent_window w662P 281 w662Q w662N w662U 10 2
    w662PrimeP w662PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w662Complete : intervalExcluded 2 w662U :=
  intervalExcluded_join _ _ _ _ w661Complete w662Window (by decide +kernel)
theorem gap_at_least_three_w662 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w662U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w662Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w662PrimeQ
#print axioms w662Window
#print axioms gap_at_least_three_w662
end Erdos287
