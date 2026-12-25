module
public import W364
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w365P : Nat := 28380707
def w365H : Nat := w365P^445
def w365N : Nat := 6*w365H
def w365Q : Nat := w365N+1
def w365U : Nat := 13590*(w365N/5000)
private theorem w365BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w365BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w365BasePrime80627 : Nat.Prime 80627 := by norm_num
private theorem w365BasePrime14190353 : Nat.Prime 14190353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(11,1),(80627,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w365BasePrime2 | exact w365BasePrime11 | exact w365BasePrime80627
  · decide +kernel
private theorem w365BasePrime28380707 : Nat.Prime 28380707 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(14190353,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w365BasePrime2 | exact w365BasePrime14190353
  · decide +kernel
theorem w365PrimeP : w365P.Prime := w365BasePrime28380707
theorem w365PrimeQ : w365Q.Prime :=
  prime_power_pocklington_fast w365P 445 w365Q 2 w365PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w365Window : intervalExcluded (w365N+1) w365U :=
  prime_power_adjacent_window w365P 444 w365Q w365N w365U 16 2
    w365PrimeP w365PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w365Complete : intervalExcluded 2 w365U :=
  intervalExcluded_join _ _ _ _ w364Complete w365Window (by decide +kernel)
theorem gap_at_least_three_w365 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w365U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w365Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w365PrimeQ
#print axioms w365Window
#print axioms gap_at_least_three_w365
end Erdos287
