module
public import W234
public import MatrixPowMod
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w235P : Nat := 11545301
def w235H : Nat := w235P^466
def w235N : Nat := 2*w235H
def w235Q : Nat := w235N-1
def w235U : Nat := 13590*(w235Q/5000)
private theorem w235BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w235BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w235BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w235BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w235BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w235BasePrime11545301 : Nat.Prime 11545301 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(5,2),(13,1),(83,1),(107,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w235BasePrime2 | exact w235BasePrime5 | exact w235BasePrime13 | exact w235BasePrime83 | exact w235BasePrime107
  · decide +kernel
theorem w235PrimeP : w235P.Prime := w235BasePrime11545301
theorem w235PrimeQ : w235Q.Prime :=
  matrix_pocklington_fast w235P 466 w235Q w235N 5 10935 w235PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w235Window : intervalExcluded (w235Q+1) w235U :=
  prime_power_adjacent_window_both w235Q 0 w235P 465 w235Q w235U 2 5
    w235PrimeQ w235PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w235Complete : intervalExcluded 2 w235U :=
  intervalExcluded_join _ _ _ _ w234Complete w235Window (by decide +kernel)
theorem gap_at_least_three_w235 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w235U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w235Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w235PrimeQ
#print axioms w235Window
#print axioms gap_at_least_three_w235
end Erdos287
