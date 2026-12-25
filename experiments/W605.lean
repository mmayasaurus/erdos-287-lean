module
public import W604
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w605P : Nat := 14782327444559
def w605H : Nat := w605P^255
def w605N : Nat := 10*w605H
def w605Q : Nat := w605N-1
def w605U : Nat := 13590*(w605Q/5000)
private theorem w605BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w605BasePrime11933 : Nat.Prime 11933 := by norm_num
private theorem w605BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w605BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w605BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w605BasePrime417941 : Nat.Prime 417941 := by norm_num
private theorem w605BasePrime619388563 : Nat.Prime 619388563 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13,1),(19,1),(417941,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w605BasePrime2 | exact w605BasePrime3 | exact w605BasePrime13 | exact w605BasePrime19 | exact w605BasePrime417941
  · decide +kernel
private theorem w605BasePrime14782327444559 : Nat.Prime 14782327444559 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(11933,1),(619388563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w605BasePrime2 | exact w605BasePrime11933 | exact w605BasePrime619388563
  · decide +kernel
theorem w605PrimeP : w605P.Prime := w605BasePrime14782327444559
theorem w605PrimeQ : w605Q.Prime :=
  companion_pair_pocklington w605P 255 w605Q w605N 5 11161 w605PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w605Window : intervalExcluded (w605Q+1) w605U :=
  prime_power_adjacent_window_both w605Q 0 w605P 254 w605Q w605U 2 27
    w605PrimeQ w605PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w605Complete : intervalExcluded 2 w605U :=
  intervalExcluded_join _ _ _ _ w604Complete w605Window (by decide +kernel)
theorem gap_at_least_three_w605 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w605U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w605Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w605PrimeQ
#print axioms w605Window
#print axioms gap_at_least_three_w605
end Erdos287
