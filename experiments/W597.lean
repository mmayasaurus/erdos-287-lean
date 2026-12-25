module
public import W596
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w597P : Nat := 62642502161
def w597H : Nat := w597P^311
def w597N : Nat := 2*w597H
def w597Q : Nat := w597N+1
def w597U : Nat := 13590*(w597N/5000)
private theorem w597BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w597BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w597BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w597BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w597BasePrime1367 : Nat.Prime 1367 := by norm_num
private theorem w597BasePrime111861611 : Nat.Prime 111861611 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,2),(167,1),(1367,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w597BasePrime2 | exact w597BasePrime5 | exact w597BasePrime7 | exact w597BasePrime167 | exact w597BasePrime1367
  · decide +kernel
private theorem w597BasePrime62642502161 : Nat.Prime 62642502161 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,4),(5,1),(7,1),(111861611,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w597BasePrime2 | exact w597BasePrime5 | exact w597BasePrime7 | exact w597BasePrime111861611
  · decide +kernel
theorem w597PrimeP : w597P.Prime := w597BasePrime62642502161
theorem w597PrimeQ : w597Q.Prime :=
  prime_power_pocklington_fast w597P 311 w597Q 2 w597PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w597Window : intervalExcluded (w597N+1) w597U :=
  prime_power_adjacent_window w597P 310 w597Q w597N w597U 5 2
    w597PrimeP w597PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w597Complete : intervalExcluded 2 w597U :=
  intervalExcluded_join _ _ _ _ w596Complete w597Window (by decide +kernel)
theorem gap_at_least_three_w597 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w597U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w597Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w597PrimeQ
#print axioms w597Window
#print axioms gap_at_least_three_w597
end Erdos287
