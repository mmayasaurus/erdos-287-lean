module
public import W667
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w668P : Nat := 8391457
def w668H : Nat := w668P^487
def w668N : Nat := 4*w668H
def w668Q : Nat := w668N+1
def w668U : Nat := 13590*(w668N/5000)
private theorem w668BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w668BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w668BasePrime29137 : Nat.Prime 29137 := by norm_num
private theorem w668BasePrime8391457 : Nat.Prime 8391457 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,5),(3,2),(29137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w668BasePrime2 | exact w668BasePrime3 | exact w668BasePrime29137
  · decide +kernel
theorem w668PrimeP : w668P.Prime := w668BasePrime8391457
theorem w668PrimeQ : w668Q.Prime :=
  prime_power_pocklington_fast w668P 487 w668Q 2 w668PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w668Window : intervalExcluded (w668N+1) w668U :=
  prime_power_adjacent_window w668P 486 w668Q w668N w668U 10 2
    w668PrimeP w668PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w668Complete : intervalExcluded 2 w668U :=
  intervalExcluded_join _ _ _ _ w667Complete w668Window (by decide +kernel)
theorem gap_at_least_three_w668 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w668U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w668Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w668PrimeQ
#print axioms w668Window
#print axioms gap_at_least_three_w668
end Erdos287
