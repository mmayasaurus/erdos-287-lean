module
public import W205
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w206P : Nat := 536803
def w206H : Nat := w206P^573
def w206N : Nat := 4*w206H
def w206Q : Nat := w206N+1
def w206U : Nat := 13590*(w206N/5000)
theorem w206PrimeP : w206P.Prime := by norm_num [w206P]
theorem w206PrimeQ : w206Q.Prime :=
  prime_power_pocklington_fast w206P 573 w206Q 2 w206PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w206Window : intervalExcluded (w206N+1) w206U :=
  prime_power_adjacent_window w206P 572 w206Q w206N w206U 10 2
    w206PrimeP w206PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w206Complete : intervalExcluded 2 w206U :=
  intervalExcluded_join _ _ _ _ w205Complete w206Window (by decide +kernel)
theorem gap_at_least_three_w206 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w206U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w206Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w206PrimeQ
#print axioms w206Window
#print axioms gap_at_least_three_w206
end Erdos287
