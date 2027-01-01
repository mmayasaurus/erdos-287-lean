module
public import W1492
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1493P : Nat := 602809887803
def w1493H : Nat := w1493P^299
def w1493N : Nat := 6*w1493H
def w1493Q : Nat := w1493N+1
def w1493U : Nat := 13590*(w1493N/5000)
private theorem w1493BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1493BasePrime55931 : Nat.Prime 55931 := by norm_num
private theorem w1493BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1493BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1493BasePrime263 : Nat.Prime 263 := by norm_num
private theorem w1493BasePrime683 : Nat.Prime 683 := by norm_num
private theorem w1493BasePrime5388871 : Nat.Prime 5388871 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(263,1),(683,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1493BasePrime2 | exact w1493BasePrime3 | exact w1493BasePrime5 | exact w1493BasePrime263 | exact w1493BasePrime683
  · decide +kernel
private theorem w1493BasePrime602809887803 : Nat.Prime 602809887803 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(55931,1),(5388871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1493BasePrime2 | exact w1493BasePrime55931 | exact w1493BasePrime5388871
  · decide +kernel
theorem w1493PrimeP : w1493P.Prime := w1493BasePrime602809887803
theorem w1493PrimeQ : w1493Q.Prime :=
  prime_power_pocklington_fast w1493P 299 w1493Q 2 w1493PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1493Window : intervalExcluded (w1493N+1) w1493U :=
  prime_power_adjacent_window w1493P 298 w1493Q w1493N w1493U 16 2
    w1493PrimeP w1493PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1493Complete : intervalExcluded 2 w1493U :=
  intervalExcluded_join _ _ _ _ w1492Complete w1493Window (by decide +kernel)
theorem gap_at_least_three_w1493 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1493U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1493Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1493PrimeQ
#print axioms w1493Window
#print axioms gap_at_least_three_w1493
end Erdos287
