module
public import W789
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w790P : Nat := 288423263
def w790H : Nat := w790P^401
def w790N : Nat := 6*w790H
def w790Q : Nat := w790N+1
def w790U : Nat := 13590*(w790N/5000)
private theorem w790BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w790BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w790BasePrime401 : Nat.Prime 401 := by norm_num
private theorem w790BasePrime35963 : Nat.Prime 35963 := by norm_num
private theorem w790BasePrime144211631 : Nat.Prime 144211631 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(401,1),(35963,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w790BasePrime2 | exact w790BasePrime5 | exact w790BasePrime401 | exact w790BasePrime35963
  · decide +kernel
private theorem w790BasePrime288423263 : Nat.Prime 288423263 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(144211631,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w790BasePrime2 | exact w790BasePrime144211631
  · decide +kernel
theorem w790PrimeP : w790P.Prime := w790BasePrime288423263
theorem w790PrimeQ : w790Q.Prime :=
  prime_power_pocklington_fast w790P 401 w790Q 2 w790PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w790Window : intervalExcluded (w790N+1) w790U :=
  prime_power_adjacent_window w790P 400 w790Q w790N w790U 16 2
    w790PrimeP w790PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w790Complete : intervalExcluded 2 w790U :=
  intervalExcluded_join _ _ _ _ w789Complete w790Window (by decide +kernel)
theorem gap_at_least_three_w790 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w790U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w790Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w790PrimeQ
#print axioms w790Window
#print axioms gap_at_least_three_w790
end Erdos287
