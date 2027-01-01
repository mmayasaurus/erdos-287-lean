module
public import W1658
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1659P : Nat := 5521748081
def w1659H : Nat := w1659P^365
def w1659N : Nat := 2*w1659H
def w1659Q : Nat := w1659N+1
def w1659U : Nat := 13590*(w1659N/5000)
private theorem w1659BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1659BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1659BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1659BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1659BasePrime41281 : Nat.Prime 41281 := by norm_num
private theorem w1659BasePrime3632729 : Nat.Prime 3632729 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(11,1),(41281,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1659BasePrime2 | exact w1659BasePrime11 | exact w1659BasePrime41281
  · decide +kernel
private theorem w1659BasePrime5521748081 : Nat.Prime 5521748081 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(19,1),(3632729,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1659BasePrime2 | exact w1659BasePrime5 | exact w1659BasePrime19 | exact w1659BasePrime3632729
  · decide +kernel
theorem w1659PrimeP : w1659P.Prime := w1659BasePrime5521748081
theorem w1659PrimeQ : w1659Q.Prime :=
  prime_power_pocklington_fast w1659P 365 w1659Q 2 w1659PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1659Window : intervalExcluded (w1659N+1) w1659U :=
  prime_power_adjacent_window w1659P 364 w1659Q w1659N w1659U 5 2
    w1659PrimeP w1659PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1659Complete : intervalExcluded 2 w1659U :=
  intervalExcluded_join _ _ _ _ w1658Complete w1659Window (by decide +kernel)
theorem gap_at_least_three_w1659 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1659U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1659Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1659PrimeQ
#print axioms w1659Window
#print axioms gap_at_least_three_w1659
end Erdos287
