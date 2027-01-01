module
public import W1648
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1649P : Nat := 3590635889179
def w1649H : Nat := w1649P^283
def w1649N : Nat := 8*w1649H
def w1649Q : Nat := w1649N-1
def w1649U : Nat := 13590*(w1649Q/5000)
private theorem w1649BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1649BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1649BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1649BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1649BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1649BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1649BasePrime1301 : Nat.Prime 1301 := by norm_num
private theorem w1649BasePrime100291489 : Nat.Prime 100291489 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,5),(3,1),(11,1),(73,1),(1301,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1649BasePrime2 | exact w1649BasePrime3 | exact w1649BasePrime11 | exact w1649BasePrime73 | exact w1649BasePrime1301
  · decide +kernel
private theorem w1649BasePrime3590635889179 : Nat.Prime 3590635889179 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,4),(13,1),(17,1),(100291489,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1649BasePrime2 | exact w1649BasePrime3 | exact w1649BasePrime13 | exact w1649BasePrime17 | exact w1649BasePrime100291489
  · decide +kernel
theorem w1649PrimeP : w1649P.Prime := w1649BasePrime3590635889179
theorem w1649PrimeQ : w1649Q.Prime :=
  companion_pair_pocklington w1649P 283 w1649Q w1649N 4 11808 w1649PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1649Window : intervalExcluded (w1649Q+1) w1649U :=
  prime_power_adjacent_window_both w1649Q 0 w1649P 282 w1649Q w1649U 2 21
    w1649PrimeQ w1649PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1649Complete : intervalExcluded 2 w1649U :=
  intervalExcluded_join _ _ _ _ w1648Complete w1649Window (by decide +kernel)
theorem gap_at_least_three_w1649 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1649U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1649Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1649PrimeQ
#print axioms w1649Window
#print axioms gap_at_least_three_w1649
end Erdos287
