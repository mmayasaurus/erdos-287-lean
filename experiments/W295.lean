module
public import W294
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w295P : Nat := 14575840049
def w295H : Nat := w295P^325
def w295N : Nat := 8*w295H
def w295Q : Nat := w295N+1
def w295U : Nat := 13590*(w295N/5000)
private theorem w295BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w295BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w295BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w295BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w295BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w295BasePrime463 : Nat.Prime 463 := by norm_num
private theorem w295BasePrime14575840049 : Nat.Prime 14575840049 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(7,1),(11,2),(23,1),(101,1),(463,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w295BasePrime2 | exact w295BasePrime7 | exact w295BasePrime11 | exact w295BasePrime23 | exact w295BasePrime101 | exact w295BasePrime463
  · decide +kernel
theorem w295PrimeP : w295P.Prime := w295BasePrime14575840049
theorem w295PrimeQ : w295Q.Prime :=
  prime_power_pocklington_fast w295P 325 w295Q 2 w295PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w295Window : intervalExcluded (w295N+1) w295U :=
  prime_power_adjacent_window w295P 324 w295Q w295N w295U 21 2
    w295PrimeP w295PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w295Complete : intervalExcluded 2 w295U :=
  intervalExcluded_join _ _ _ _ w294Complete w295Window (by decide +kernel)
theorem gap_at_least_three_w295 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w295U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w295Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w295PrimeQ
#print axioms w295Window
#print axioms gap_at_least_three_w295
end Erdos287
