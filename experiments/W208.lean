module
public import W207
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w208P : Nat := 537373
def w208H : Nat := w208P^573
def w208N : Nat := 4*w208H
def w208Q : Nat := w208N+1
def w208U : Nat := 13590*(w208N/5000)
theorem w208PrimeP : w208P.Prime := by norm_num [w208P]
theorem w208PrimeQ : w208Q.Prime :=
  prime_power_pocklington_fast w208P 573 w208Q 2 w208PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w208Window : intervalExcluded (w208N+1) w208U :=
  prime_power_adjacent_window w208P 572 w208Q w208N w208U 10 2
    w208PrimeP w208PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w208Complete : intervalExcluded 2 w208U :=
  intervalExcluded_join _ _ _ _ w207Complete w208Window (by decide +kernel)
theorem gap_at_least_three_w208 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w208U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w208Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w208PrimeQ
#print axioms w208Window
#print axioms gap_at_least_three_w208
end Erdos287
