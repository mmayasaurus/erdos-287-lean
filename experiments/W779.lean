module
public import W778
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w779P : Nat := 2472412451
def w779H : Nat := w779P^361
def w779N : Nat := 2*w779H
def w779Q : Nat := w779N+1
def w779U : Nat := 13590*(w779N/5000)
private theorem w779BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w779BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w779BasePrime157 : Nat.Prime 157 := by norm_num
private theorem w779BasePrime314957 : Nat.Prime 314957 := by norm_num
private theorem w779BasePrime2472412451 : Nat.Prime 2472412451 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,2),(157,1),(314957,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w779BasePrime2 | exact w779BasePrime5 | exact w779BasePrime157 | exact w779BasePrime314957
  · decide +kernel
theorem w779PrimeP : w779P.Prime := w779BasePrime2472412451
theorem w779PrimeQ : w779Q.Prime :=
  prime_power_pocklington_fast w779P 361 w779Q 2 w779PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w779Window : intervalExcluded (w779N+1) w779U :=
  prime_power_adjacent_window w779P 360 w779Q w779N w779U 5 2
    w779PrimeP w779PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w779Complete : intervalExcluded 2 w779U :=
  intervalExcluded_join _ _ _ _ w778Complete w779Window (by decide +kernel)
theorem gap_at_least_three_w779 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w779U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w779Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w779PrimeQ
#print axioms w779Window
#print axioms gap_at_least_three_w779
end Erdos287
