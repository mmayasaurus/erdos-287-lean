module
public import W1222
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1223P : Nat := 18802123
def w1223H : Nat := w1223P^478
def w1223N : Nat := 4*w1223H
def w1223Q : Nat := w1223N+1
def w1223U : Nat := 13590*(w1223N/5000)
private theorem w1223BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1223BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1223BasePrime577 : Nat.Prime 577 := by norm_num
private theorem w1223BasePrime5431 : Nat.Prime 5431 := by norm_num
private theorem w1223BasePrime18802123 : Nat.Prime 18802123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(577,1),(5431,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1223BasePrime2 | exact w1223BasePrime3 | exact w1223BasePrime577 | exact w1223BasePrime5431
  · decide +kernel
theorem w1223PrimeP : w1223P.Prime := w1223BasePrime18802123
theorem w1223PrimeQ : w1223Q.Prime :=
  prime_power_pocklington_fast w1223P 478 w1223Q 2 w1223PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1223Window : intervalExcluded (w1223N+1) w1223U :=
  prime_power_adjacent_window w1223P 477 w1223Q w1223N w1223U 10 2
    w1223PrimeP w1223PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1223Complete : intervalExcluded 2 w1223U :=
  intervalExcluded_join _ _ _ _ w1222Complete w1223Window (by decide +kernel)
theorem gap_at_least_three_w1223 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1223U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1223Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1223PrimeQ
#print axioms w1223Window
#print axioms gap_at_least_three_w1223
end Erdos287
