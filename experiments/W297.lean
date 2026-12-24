module
public import W296
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w297P : Nat := 158691396431
def w297H : Nat := w297P^295
def w297N : Nat := 2*w297H
def w297Q : Nat := w297N+1
def w297U : Nat := 13590*(w297N/5000)
private theorem w297BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w297BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w297BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w297BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w297BasePrime1721 : Nat.Prime 1721 := by norm_num
private theorem w297BasePrime28027 : Nat.Prime 28027 := by norm_num
private theorem w297BasePrime158691396431 : Nat.Prime 158691396431 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,1),(5,1),(7,1),(47,1),(1721,1),(28027,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w297BasePrime2 | exact w297BasePrime5 | exact w297BasePrime7 | exact w297BasePrime47 | exact w297BasePrime1721 | exact w297BasePrime28027
  · decide +kernel
theorem w297PrimeP : w297P.Prime := w297BasePrime158691396431
theorem w297PrimeQ : w297Q.Prime :=
  prime_power_pocklington_fast w297P 295 w297Q 2 w297PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w297Window : intervalExcluded (w297N+1) w297U :=
  prime_power_adjacent_window w297P 294 w297Q w297N w297U 5 2
    w297PrimeP w297PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w297Complete : intervalExcluded 2 w297U :=
  intervalExcluded_join _ _ _ _ w296Complete w297Window (by decide +kernel)
theorem gap_at_least_three_w297 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w297U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w297Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w297PrimeQ
#print axioms w297Window
#print axioms gap_at_least_three_w297
end Erdos287
