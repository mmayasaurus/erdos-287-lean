module
public import W208
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w209P : Nat := 410359
def w209H : Nat := w209P^585
def w209N : Nat := 4*w209H
def w209Q : Nat := w209N+1
def w209U : Nat := 13590*(w209N/5000)
theorem w209PrimeP : w209P.Prime := by norm_num [w209P]
theorem w209PrimeQ : w209Q.Prime :=
  prime_power_pocklington_fast w209P 585 w209Q 2 w209PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w209Window : intervalExcluded (w209N+1) w209U :=
  prime_power_adjacent_window w209P 584 w209Q w209N w209U 10 2
    w209PrimeP w209PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w209Complete : intervalExcluded 2 w209U :=
  intervalExcluded_join _ _ _ _ w208Complete w209Window (by decide +kernel)
theorem gap_at_least_three_w209 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w209U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w209Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w209PrimeQ
#print axioms w209Window
#print axioms gap_at_least_three_w209
end Erdos287
