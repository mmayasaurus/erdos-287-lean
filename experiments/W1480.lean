module
public import W1479
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1480P : Nat := 2441948291
def w1480H : Nat := w1480P^375
def w1480N : Nat := 2*w1480H
def w1480Q : Nat := w1480N+1
def w1480U : Nat := 13590*(w1480N/5000)
private theorem w1480BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1480BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1480BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1480BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w1480BasePrime148537 : Nat.Prime 148537 := by norm_num
private theorem w1480BasePrime244194829 : Nat.Prime 244194829 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(137,1),(148537,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1480BasePrime2 | exact w1480BasePrime3 | exact w1480BasePrime137 | exact w1480BasePrime148537
  · decide +kernel
private theorem w1480BasePrime2441948291 : Nat.Prime 2441948291 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(244194829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1480BasePrime2 | exact w1480BasePrime5 | exact w1480BasePrime244194829
  · decide +kernel
theorem w1480PrimeP : w1480P.Prime := w1480BasePrime2441948291
theorem w1480PrimeQ : w1480Q.Prime :=
  prime_power_pocklington_fast w1480P 375 w1480Q 2 w1480PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1480Window : intervalExcluded (w1480N+1) w1480U :=
  prime_power_adjacent_window w1480P 374 w1480Q w1480N w1480U 5 2
    w1480PrimeP w1480PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1480Complete : intervalExcluded 2 w1480U :=
  intervalExcluded_join _ _ _ _ w1479Complete w1480Window (by decide +kernel)
theorem gap_at_least_three_w1480 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1480U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1480Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1480PrimeQ
#print axioms w1480Window
#print axioms gap_at_least_three_w1480
end Erdos287
