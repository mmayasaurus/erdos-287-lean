module
public import W897
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w898P : Nat := 5005082623
def w898H : Nat := w898P^352
def w898N : Nat := 2*w898H
def w898Q : Nat := w898N-1
def w898U : Nat := 13590*(w898Q/5000)
private theorem w898BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w898BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w898BasePrime9479 : Nat.Prime 9479 := by norm_num
private theorem w898BasePrime88003 : Nat.Prime 88003 := by norm_num
private theorem w898BasePrime5005082623 : Nat.Prime 5005082623 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(9479,1),(88003,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w898BasePrime2 | exact w898BasePrime3 | exact w898BasePrime9479 | exact w898BasePrime88003
  · decide +kernel
theorem w898PrimeP : w898P.Prime := w898BasePrime5005082623
theorem w898PrimeQ : w898Q.Prime :=
  companion_pair_pocklington w898P 352 w898Q w898N 5 11344 w898PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w898Window : intervalExcluded (w898Q+1) w898U :=
  prime_power_adjacent_window_both w898Q 0 w898P 351 w898Q w898U 2 5
    w898PrimeQ w898PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w898Complete : intervalExcluded 2 w898U :=
  intervalExcluded_join _ _ _ _ w897Complete w898Window (by decide +kernel)
theorem gap_at_least_three_w898 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w898U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w898Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w898PrimeQ
#print axioms w898Window
#print axioms gap_at_least_three_w898
end Erdos287
