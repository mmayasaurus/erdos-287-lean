module
public import W684
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w685P : Nat := 427390001
def w685H : Nat := w685P^391
def w685N : Nat := 4*w685H
def w685Q : Nat := w685N-1
def w685U : Nat := 13590*(w685Q/5000)
private theorem w685BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w685BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w685BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w685BasePrime541 : Nat.Prime 541 := by norm_num
private theorem w685BasePrime427390001 : Nat.Prime 427390001 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,4),(79,1),(541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w685BasePrime2 | exact w685BasePrime5 | exact w685BasePrime79 | exact w685BasePrime541
  · decide +kernel
theorem w685PrimeP : w685P.Prime := w685BasePrime427390001
theorem w685PrimeQ : w685Q.Prime :=
  companion_pair_pocklington w685P 391 w685Q w685N 3 11214 w685PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w685Window : intervalExcluded (w685Q+1) w685U :=
  prime_power_adjacent_window_both w685Q 0 w685P 390 w685Q w685U 2 10
    w685PrimeQ w685PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w685Complete : intervalExcluded 2 w685U :=
  intervalExcluded_join _ _ _ _ w684Complete w685Window (by decide +kernel)
theorem gap_at_least_three_w685 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w685U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w685Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w685PrimeQ
#print axioms w685Window
#print axioms gap_at_least_three_w685
end Erdos287
