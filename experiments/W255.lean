module
public import W254
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w255P : Nat := 242654089
def w255H : Nat := w255P^393
def w255N : Nat := 4*w255H
def w255Q : Nat := w255N+1
def w255U : Nat := 13590*(w255N/5000)
private theorem w255BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w255BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w255BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w255BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w255BasePrime6047 : Nat.Prime 6047 := by norm_num
private theorem w255BasePrime5055293 : Nat.Prime 5055293 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(19,1),(6047,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w255BasePrime2 | exact w255BasePrime11 | exact w255BasePrime19 | exact w255BasePrime6047
  · decide +kernel
private theorem w255BasePrime10110587 : Nat.Prime 10110587 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5055293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w255BasePrime2 | exact w255BasePrime5055293
  · decide +kernel
private theorem w255BasePrime242654089 : Nat.Prime 242654089 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(10110587,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w255BasePrime2 | exact w255BasePrime3 | exact w255BasePrime10110587
  · decide +kernel
theorem w255PrimeP : w255P.Prime := w255BasePrime242654089
theorem w255PrimeQ : w255Q.Prime :=
  prime_power_pocklington_fast w255P 393 w255Q 2 w255PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w255Window : intervalExcluded (w255N+1) w255U :=
  prime_power_adjacent_window w255P 392 w255Q w255N w255U 10 2
    w255PrimeP w255PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w255Complete : intervalExcluded 2 w255U :=
  intervalExcluded_join _ _ _ _ w254Complete w255Window (by decide +kernel)
theorem gap_at_least_three_w255 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w255U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w255Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w255PrimeQ
#print axioms w255Window
#print axioms gap_at_least_three_w255
end Erdos287
