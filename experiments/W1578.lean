module
public import W1577
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1578P : Nat := 18039078375727
def w1578H : Nat := w1578P^267
def w1578N : Nat := 6*w1578H
def w1578Q : Nat := w1578N+1
def w1578U : Nat := 13590*(w1578N/5000)
private theorem w1578BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1578BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1578BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1578BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1578BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1578BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w1578BasePrime593 : Nat.Prime 593 := by norm_num
private theorem w1578BasePrime44234243 : Nat.Prime 44234243 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(13,1),(19,1),(151,1),(593,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1578BasePrime2 | exact w1578BasePrime13 | exact w1578BasePrime19 | exact w1578BasePrime151 | exact w1578BasePrime593
  · decide +kernel
private theorem w1578BasePrime88468487 : Nat.Prime 88468487 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(44234243,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1578BasePrime2 | exact w1578BasePrime44234243
  · decide +kernel
private theorem w1578BasePrime8492974753 : Nat.Prime 8492974753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(88468487,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1578BasePrime2 | exact w1578BasePrime3 | exact w1578BasePrime88468487
  · decide +kernel
private theorem w1578BasePrime50957848519 : Nat.Prime 50957848519 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(8492974753,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1578BasePrime2 | exact w1578BasePrime3 | exact w1578BasePrime8492974753
  · decide +kernel
private theorem w1578BasePrime18039078375727 : Nat.Prime 18039078375727 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(3,1),(59,1),(50957848519,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1578BasePrime2 | exact w1578BasePrime3 | exact w1578BasePrime59 | exact w1578BasePrime50957848519
  · decide +kernel
theorem w1578PrimeP : w1578P.Prime := w1578BasePrime18039078375727
theorem w1578PrimeQ : w1578Q.Prime :=
  prime_power_pocklington_fast w1578P 267 w1578Q 2 w1578PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1578Window : intervalExcluded (w1578N+1) w1578U :=
  prime_power_adjacent_window w1578P 266 w1578Q w1578N w1578U 16 2
    w1578PrimeP w1578PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1578Complete : intervalExcluded 2 w1578U :=
  intervalExcluded_join _ _ _ _ w1577Complete w1578Window (by decide +kernel)
theorem gap_at_least_three_w1578 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1578U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1578Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1578PrimeQ
#print axioms w1578Window
#print axioms gap_at_least_three_w1578
end Erdos287
