module
public import W926
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w927P : Nat := 18073993356697
def w927H : Nat := w927P^258
def w927N : Nat := 10*w927H
def w927Q : Nat := w927N+1
def w927U : Nat := 13590*(w927N/5000)
private theorem w927BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w927BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w927BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w927BasePrime1033 : Nat.Prime 1033 := by norm_num
private theorem w927BasePrime221723 : Nat.Prime 221723 := by norm_num
private theorem w927BasePrime5496956617 : Nat.Prime 5496956617 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,3),(3,1),(1033,1),(221723,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w927BasePrime2 | exact w927BasePrime3 | exact w927BasePrime1033 | exact w927BasePrime221723
  · decide +kernel
private theorem w927BasePrime18073993356697 : Nat.Prime 18073993356697 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(137,1),(5496956617,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w927BasePrime2 | exact w927BasePrime3 | exact w927BasePrime137 | exact w927BasePrime5496956617
  · decide +kernel
theorem w927PrimeP : w927P.Prime := w927BasePrime18073993356697
theorem w927PrimeQ : w927Q.Prime :=
  prime_power_pocklington_fast w927P 258 w927Q 2 w927PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w927Window : intervalExcluded (w927N+1) w927U :=
  prime_power_adjacent_window w927P 257 w927Q w927N w927U 27 2
    w927PrimeP w927PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w927Complete : intervalExcluded 2 w927U :=
  intervalExcluded_join _ _ _ _ w926Complete w927Window (by decide +kernel)
theorem gap_at_least_three_w927 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w927U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w927Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w927PrimeQ
#print axioms w927Window
#print axioms gap_at_least_three_w927
end Erdos287
