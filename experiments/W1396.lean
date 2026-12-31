module
public import W1395
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1396P : Nat := 709628230327
def w1396H : Nat := w1396P^296
def w1396N : Nat := 8*w1396H
def w1396Q : Nat := w1396N-1
def w1396U : Nat := 13590*(w1396Q/5000)
private theorem w1396BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1396BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1396BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1396BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1396BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w1396BasePrime483773 : Nat.Prime 483773 := by norm_num
private theorem w1396BasePrime709628230327 : Nat.Prime 709628230327 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(17,1),(73,1),(197,1),(483773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1396BasePrime2 | exact w1396BasePrime3 | exact w1396BasePrime17 | exact w1396BasePrime73 | exact w1396BasePrime197 | exact w1396BasePrime483773
  · decide +kernel
theorem w1396PrimeP : w1396P.Prime := w1396BasePrime709628230327
theorem w1396PrimeQ : w1396Q.Prime :=
  companion_pair_pocklington w1396P 296 w1396Q w1396N 3 11658 w1396PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1396Window : intervalExcluded (w1396Q+1) w1396U :=
  prime_power_adjacent_window_both w1396Q 0 w1396P 295 w1396Q w1396U 2 21
    w1396PrimeQ w1396PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1396Complete : intervalExcluded 2 w1396U :=
  intervalExcluded_join _ _ _ _ w1395Complete w1396Window (by decide +kernel)
theorem gap_at_least_three_w1396 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1396U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1396Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1396PrimeQ
#print axioms w1396Window
#print axioms gap_at_least_three_w1396
end Erdos287
