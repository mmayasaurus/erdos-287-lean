module
public import W206
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w207P : Nat := 16913089987
def w207H : Nat := w207P^321
def w207N : Nat := 4*w207H
def w207Q : Nat := w207N+1
def w207U : Nat := 13590*(w207N/5000)
theorem w207PrimeP : w207P.Prime := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,1),(311,1),(697217,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
theorem w207PrimeQ : w207Q.Prime :=
  prime_power_pocklington_fast w207P 321 w207Q 2 w207PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w207Window : intervalExcluded (w207N+1) w207U :=
  prime_power_adjacent_window w207P 320 w207Q w207N w207U 10 2
    w207PrimeP w207PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w207Complete : intervalExcluded 2 w207U :=
  intervalExcluded_join _ _ _ _ w206Complete w207Window (by decide +kernel)
theorem gap_at_least_three_w207 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w207U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w207Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w207PrimeQ
#print axioms w207Window
#print axioms gap_at_least_three_w207
end Erdos287
