module
public import W471
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w472P : Nat := 702272107
def w472H : Nat := w472P^377
def w472N : Nat := 4*w472H
def w472Q : Nat := w472N+1
def w472U : Nat := 13590*(w472N/5000)
private theorem w472BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w472BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w472BasePrime601 : Nat.Prime 601 := by norm_num
private theorem w472BasePrime7213 : Nat.Prime 7213 := by norm_num
private theorem w472BasePrime702272107 : Nat.Prime 702272107 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,4),(601,1),(7213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w472BasePrime2 | exact w472BasePrime3 | exact w472BasePrime601 | exact w472BasePrime7213
  · decide +kernel
theorem w472PrimeP : w472P.Prime := w472BasePrime702272107
theorem w472PrimeQ : w472Q.Prime :=
  prime_power_pocklington_fast w472P 377 w472Q 2 w472PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w472Window : intervalExcluded (w472N+1) w472U :=
  prime_power_adjacent_window w472P 376 w472Q w472N w472U 10 2
    w472PrimeP w472PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w472Complete : intervalExcluded 2 w472U :=
  intervalExcluded_join _ _ _ _ w471Complete w472Window (by decide +kernel)
theorem gap_at_least_three_w472 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w472U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w472Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w472PrimeQ
#print axioms w472Window
#print axioms gap_at_least_three_w472
end Erdos287
