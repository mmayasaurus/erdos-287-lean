module
public import W1035
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1036P : Nat := 228087689707
def w1036H : Nat := w1036P^303
def w1036N : Nat := 4*w1036H
def w1036Q : Nat := w1036N+1
def w1036U : Nat := 13590*(w1036N/5000)
private theorem w1036BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1036BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1036BasePrime54877 : Nat.Prime 54877 := by norm_num
private theorem w1036BasePrime57727 : Nat.Prime 57727 := by norm_num
private theorem w1036BasePrime12671538317 : Nat.Prime 12671538317 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(54877,1),(57727,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1036BasePrime2 | exact w1036BasePrime54877 | exact w1036BasePrime57727
  · decide +kernel
private theorem w1036BasePrime228087689707 : Nat.Prime 228087689707 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(12671538317,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1036BasePrime2 | exact w1036BasePrime3 | exact w1036BasePrime12671538317
  · decide +kernel
theorem w1036PrimeP : w1036P.Prime := w1036BasePrime228087689707
theorem w1036PrimeQ : w1036Q.Prime :=
  prime_power_pocklington_fast w1036P 303 w1036Q 2 w1036PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1036Window : intervalExcluded (w1036N+1) w1036U :=
  prime_power_adjacent_window w1036P 302 w1036Q w1036N w1036U 10 2
    w1036PrimeP w1036PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1036Complete : intervalExcluded 2 w1036U :=
  intervalExcluded_join _ _ _ _ w1035Complete w1036Window (by decide +kernel)
theorem gap_at_least_three_w1036 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1036U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1036Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1036PrimeQ
#print axioms w1036Window
#print axioms gap_at_least_three_w1036
end Erdos287
