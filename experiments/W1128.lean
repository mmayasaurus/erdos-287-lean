module
public import W1127
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1128P : Nat := 5531135711
def w1128H : Nat := w1128P^355
def w1128N : Nat := 6*w1128H
def w1128Q : Nat := w1128N+1
def w1128U : Nat := 13590*(w1128N/5000)
private theorem w1128BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1128BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1128BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w1128BasePrime2027 : Nat.Prime 2027 := by norm_num
private theorem w1128BasePrime2083 : Nat.Prime 2083 := by norm_num
private theorem w1128BasePrime5531135711 : Nat.Prime 5531135711 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,1),(5,1),(131,1),(2027,1),(2083,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1128BasePrime2 | exact w1128BasePrime5 | exact w1128BasePrime131 | exact w1128BasePrime2027 | exact w1128BasePrime2083
  · decide +kernel
theorem w1128PrimeP : w1128P.Prime := w1128BasePrime5531135711
theorem w1128PrimeQ : w1128Q.Prime :=
  prime_power_pocklington_fast w1128P 355 w1128Q 2 w1128PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1128Window : intervalExcluded (w1128N+1) w1128U :=
  prime_power_adjacent_window w1128P 354 w1128Q w1128N w1128U 16 2
    w1128PrimeP w1128PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1128Complete : intervalExcluded 2 w1128U :=
  intervalExcluded_join _ _ _ _ w1127Complete w1128Window (by decide +kernel)
theorem gap_at_least_three_w1128 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1128U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1128Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1128PrimeQ
#print axioms w1128Window
#print axioms gap_at_least_three_w1128
end Erdos287
