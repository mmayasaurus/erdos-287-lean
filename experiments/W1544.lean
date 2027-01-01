module
public import W1543
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1544P : Nat := 4495627
def w1544H : Nat := w1544P^531
def w1544N : Nat := 6*w1544H
def w1544Q : Nat := w1544N+1
def w1544U : Nat := 13590*(w1544N/5000)
private theorem w1544BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1544BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1544BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1544BasePrime10859 : Nat.Prime 10859 := by norm_num
private theorem w1544BasePrime4495627 : Nat.Prime 4495627 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(23,1),(10859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1544BasePrime2 | exact w1544BasePrime3 | exact w1544BasePrime23 | exact w1544BasePrime10859
  · decide +kernel
theorem w1544PrimeP : w1544P.Prime := w1544BasePrime4495627
theorem w1544PrimeQ : w1544Q.Prime :=
  prime_power_pocklington_fast w1544P 531 w1544Q 2 w1544PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1544Window : intervalExcluded (w1544N+1) w1544U :=
  prime_power_adjacent_window w1544P 530 w1544Q w1544N w1544U 16 2
    w1544PrimeP w1544PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1544Complete : intervalExcluded 2 w1544U :=
  intervalExcluded_join _ _ _ _ w1543Complete w1544Window (by decide +kernel)
theorem gap_at_least_three_w1544 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1544U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1544Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1544PrimeQ
#print axioms w1544Window
#print axioms gap_at_least_three_w1544
end Erdos287
