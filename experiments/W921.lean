module
public import W920
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w921P : Nat := 1314935819
def w921H : Nat := w921P^375
def w921N : Nat := 2*w921H
def w921Q : Nat := w921N+1
def w921U : Nat := 13590*(w921N/5000)
private theorem w921BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w921BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w921BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w921BasePrime409 : Nat.Prime 409 := by norm_num
private theorem w921BasePrime1753 : Nat.Prime 1753 := by norm_num
private theorem w921BasePrime1314935819 : Nat.Prime 1314935819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(131,1),(409,1),(1753,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w921BasePrime2 | exact w921BasePrime7 | exact w921BasePrime131 | exact w921BasePrime409 | exact w921BasePrime1753
  · decide +kernel
theorem w921PrimeP : w921P.Prime := w921BasePrime1314935819
theorem w921PrimeQ : w921Q.Prime :=
  prime_power_pocklington_fast w921P 375 w921Q 2 w921PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w921Window : intervalExcluded (w921N+1) w921U :=
  prime_power_adjacent_window w921P 374 w921Q w921N w921U 5 2
    w921PrimeP w921PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w921Complete : intervalExcluded 2 w921U :=
  intervalExcluded_join _ _ _ _ w920Complete w921Window (by decide +kernel)
theorem gap_at_least_three_w921 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w921U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w921Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w921PrimeQ
#print axioms w921Window
#print axioms gap_at_least_three_w921
end Erdos287
