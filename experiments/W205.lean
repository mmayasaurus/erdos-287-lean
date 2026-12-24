module
public import W204
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w205P : Nat := 245863
def w205H : Nat := w205P^609
def w205N : Nat := 4*w205H
def w205Q : Nat := w205N+1
def w205U : Nat := 13590*(w205N/5000)
theorem w205PrimeP : w205P.Prime := by norm_num [w205P]
theorem w205PrimeQ : w205Q.Prime :=
  prime_power_pocklington_fast w205P 609 w205Q 2 w205PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w205Window : intervalExcluded (w205N+1) w205U :=
  prime_power_adjacent_window w205P 608 w205Q w205N w205U 10 2
    w205PrimeP w205PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w205Complete : intervalExcluded 2 w205U :=
  intervalExcluded_join _ _ _ _ w204Complete w205Window (by decide +kernel)
theorem gap_at_least_three_w205 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w205U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w205Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w205PrimeQ
#print axioms w205Window
#print axioms gap_at_least_three_w205
end Erdos287
