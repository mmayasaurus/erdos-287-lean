module
public import W350
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w351P : Nat := 6280903000849
def w351H : Nat := w351P^259
def w351N : Nat := 4*w351H
def w351Q : Nat := w351N+1
def w351U : Nat := 13590*(w351N/5000)
private theorem w351BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w351BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w351BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w351BasePrime207037 : Nat.Prime 207037 := by norm_num
private theorem w351BasePrime90289 : Nat.Prime 90289 := by norm_num
private theorem w351BasePrime6280903000849 : Nat.Prime 6280903000849 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=38) (factorization:=[(2,4),(3,1),(7,1),(207037,1),(90289,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w351BasePrime2 | exact w351BasePrime3 | exact w351BasePrime7 | exact w351BasePrime207037 | exact w351BasePrime90289
  · decide +kernel
theorem w351PrimeP : w351P.Prime := w351BasePrime6280903000849
theorem w351PrimeQ : w351Q.Prime :=
  prime_power_pocklington_fast w351P 259 w351Q 2 w351PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w351Window : intervalExcluded (w351N+1) w351U :=
  prime_power_adjacent_window w351P 258 w351Q w351N w351U 10 2
    w351PrimeP w351PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w351Complete : intervalExcluded 2 w351U :=
  intervalExcluded_join _ _ _ _ w350Complete w351Window (by decide +kernel)
theorem gap_at_least_three_w351 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w351U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w351Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w351PrimeQ
#print axioms w351Window
#print axioms gap_at_least_three_w351
end Erdos287
