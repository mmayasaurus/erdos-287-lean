module
public import W682
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w683P : Nat := 718977967
def w683H : Nat := w683P^381
def w683N : Nat := 4*w683H
def w683Q : Nat := w683N+1
def w683U : Nat := 13590*(w683N/5000)
private theorem w683BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w683BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w683BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w683BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w683BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w683BasePrime1867 : Nat.Prime 1867 := by norm_num
private theorem w683BasePrime718977967 : Nat.Prime 718977967 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(53,1),(173,1),(1867,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w683BasePrime2 | exact w683BasePrime3 | exact w683BasePrime7 | exact w683BasePrime53 | exact w683BasePrime173 | exact w683BasePrime1867
  · decide +kernel
theorem w683PrimeP : w683P.Prime := w683BasePrime718977967
theorem w683PrimeQ : w683Q.Prime :=
  prime_power_pocklington_fast w683P 381 w683Q 2 w683PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w683Window : intervalExcluded (w683N+1) w683U :=
  prime_power_adjacent_window w683P 380 w683Q w683N w683U 10 2
    w683PrimeP w683PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w683Complete : intervalExcluded 2 w683U :=
  intervalExcluded_join _ _ _ _ w682Complete w683Window (by decide +kernel)
theorem gap_at_least_three_w683 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w683U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w683Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w683PrimeQ
#print axioms w683Window
#print axioms gap_at_least_three_w683
end Erdos287
