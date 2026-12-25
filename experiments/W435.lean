module
public import W434
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w435P : Nat := 9869221
def w435H : Nat := w435P^476
def w435N : Nat := 6*w435H
def w435Q : Nat := w435N+1
def w435U : Nat := 13590*(w435N/5000)
private theorem w435BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w435BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w435BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w435BasePrime54829 : Nat.Prime 54829 := by norm_num
private theorem w435BasePrime9869221 : Nat.Prime 9869221 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,2),(5,1),(54829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w435BasePrime2 | exact w435BasePrime3 | exact w435BasePrime5 | exact w435BasePrime54829
  · decide +kernel
theorem w435PrimeP : w435P.Prime := w435BasePrime9869221
theorem w435PrimeQ : w435Q.Prime :=
  prime_power_pocklington_fast w435P 476 w435Q 2 w435PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w435Window : intervalExcluded (w435N+1) w435U :=
  prime_power_adjacent_window w435P 475 w435Q w435N w435U 16 2
    w435PrimeP w435PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w435Complete : intervalExcluded 2 w435U :=
  intervalExcluded_join _ _ _ _ w434Complete w435Window (by decide +kernel)
theorem gap_at_least_three_w435 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w435U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w435Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w435PrimeQ
#print axioms w435Window
#print axioms gap_at_least_three_w435
end Erdos287
