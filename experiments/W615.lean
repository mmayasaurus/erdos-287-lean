module
public import W614
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w615P : Nat := 16899383
def w615H : Nat := w615P^465
def w615N : Nat := 2*w615H
def w615Q : Nat := w615N+1
def w615U : Nat := 13590*(w615N/5000)
private theorem w615BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w615BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w615BasePrime66533 : Nat.Prime 66533 := by norm_num
private theorem w615BasePrime16899383 : Nat.Prime 16899383 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(127,1),(66533,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w615BasePrime2 | exact w615BasePrime127 | exact w615BasePrime66533
  · decide +kernel
theorem w615PrimeP : w615P.Prime := w615BasePrime16899383
theorem w615PrimeQ : w615Q.Prime :=
  prime_power_pocklington_fast w615P 465 w615Q 2 w615PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w615Window : intervalExcluded (w615N+1) w615U :=
  prime_power_adjacent_window w615P 464 w615Q w615N w615U 5 2
    w615PrimeP w615PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w615Complete : intervalExcluded 2 w615U :=
  intervalExcluded_join _ _ _ _ w614Complete w615Window (by decide +kernel)
theorem gap_at_least_three_w615 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w615U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w615Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w615PrimeQ
#print axioms w615Window
#print axioms gap_at_least_three_w615
end Erdos287
