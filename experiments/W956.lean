module
public import W955
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w956P : Nat := 4767833353
def w956H : Nat := w956P^354
def w956N : Nat := 4*w956H
def w956Q : Nat := w956N+1
def w956U : Nat := 13590*(w956N/5000)
private theorem w956BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w956BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w956BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w956BasePrime791473 : Nat.Prime 791473 := by norm_num
private theorem w956BasePrime4767833353 : Nat.Prime 4767833353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(251,1),(791473,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w956BasePrime2 | exact w956BasePrime3 | exact w956BasePrime251 | exact w956BasePrime791473
  · decide +kernel
theorem w956PrimeP : w956P.Prime := w956BasePrime4767833353
theorem w956PrimeQ : w956Q.Prime :=
  prime_power_pocklington_fast w956P 354 w956Q 2 w956PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w956Window : intervalExcluded (w956N+1) w956U :=
  prime_power_adjacent_window w956P 353 w956Q w956N w956U 10 2
    w956PrimeP w956PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w956Complete : intervalExcluded 2 w956U :=
  intervalExcluded_join _ _ _ _ w955Complete w956Window (by decide +kernel)
theorem gap_at_least_three_w956 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w956U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w956Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w956PrimeQ
#print axioms w956Window
#print axioms gap_at_least_three_w956
end Erdos287
