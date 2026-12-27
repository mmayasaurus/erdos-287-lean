module
public import W961
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w962P : Nat := 1044414089
def w962H : Nat := w962P^380
def w962N : Nat := 6*w962H
def w962Q : Nat := w962N+1
def w962U : Nat := 13590*(w962N/5000)
private theorem w962BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w962BasePrime199 : Nat.Prime 199 := by norm_num
private theorem w962BasePrime656039 : Nat.Prime 656039 := by norm_num
private theorem w962BasePrime1044414089 : Nat.Prime 1044414089 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(199,1),(656039,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w962BasePrime2 | exact w962BasePrime199 | exact w962BasePrime656039
  · decide +kernel
theorem w962PrimeP : w962P.Prime := w962BasePrime1044414089
theorem w962PrimeQ : w962Q.Prime :=
  prime_power_pocklington_fast w962P 380 w962Q 2 w962PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w962Window : intervalExcluded (w962N+1) w962U :=
  prime_power_adjacent_window w962P 379 w962Q w962N w962U 16 2
    w962PrimeP w962PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w962Complete : intervalExcluded 2 w962U :=
  intervalExcluded_join _ _ _ _ w961Complete w962Window (by decide +kernel)
theorem gap_at_least_three_w962 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w962U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w962Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w962PrimeQ
#print axioms w962Window
#print axioms gap_at_least_three_w962
end Erdos287
