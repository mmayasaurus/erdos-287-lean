module
public import W863
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w864P : Nat := 635486147
def w864H : Nat := w864P^387
def w864N : Nat := 6*w864H
def w864Q : Nat := w864N-1
def w864U : Nat := 13590*(w864Q/5000)
private theorem w864BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w864BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w864BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w864BasePrime5581 : Nat.Prime 5581 := by norm_num
private theorem w864BasePrime635486147 : Nat.Prime 635486147 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,2),(197,1),(5581,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w864BasePrime2 | exact w864BasePrime17 | exact w864BasePrime197 | exact w864BasePrime5581
  · decide +kernel
theorem w864PrimeP : w864P.Prime := w864BasePrime635486147
theorem w864PrimeQ : w864Q.Prime :=
  companion_pair_pocklington w864P 387 w864Q w864N 3 11321 w864PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w864Window : intervalExcluded (w864Q+1) w864U :=
  prime_power_adjacent_window_both w864Q 0 w864P 386 w864Q w864U 2 16
    w864PrimeQ w864PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w864Complete : intervalExcluded 2 w864U :=
  intervalExcluded_join _ _ _ _ w863Complete w864Window (by decide +kernel)
theorem gap_at_least_three_w864 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w864U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w864Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w864PrimeQ
#print axioms w864Window
#print axioms gap_at_least_three_w864
end Erdos287
