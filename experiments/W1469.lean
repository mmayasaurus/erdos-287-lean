module
public import W1468
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1469P : Nat := 48981635250001
def w1469H : Nat := w1469P^257
def w1469N : Nat := 10*w1469H
def w1469Q : Nat := w1469N+1
def w1469U : Nat := 13590*(w1469N/5000)
private theorem w1469BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1469BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1469BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1469BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1469BasePrime131671 : Nat.Prime 131671 := by norm_num
private theorem w1469BasePrime2106737 : Nat.Prime 2106737 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(131671,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1469BasePrime2 | exact w1469BasePrime131671
  · decide +kernel
private theorem w1469BasePrime48981635250001 : Nat.Prime 48981635250001 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,1),(5,6),(31,1),(2106737,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1469BasePrime2 | exact w1469BasePrime3 | exact w1469BasePrime5 | exact w1469BasePrime31 | exact w1469BasePrime2106737
  · decide +kernel
theorem w1469PrimeP : w1469P.Prime := w1469BasePrime48981635250001
theorem w1469PrimeQ : w1469Q.Prime :=
  prime_power_pocklington_fast w1469P 257 w1469Q 2 w1469PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1469Window : intervalExcluded (w1469N+1) w1469U :=
  prime_power_adjacent_window w1469P 256 w1469Q w1469N w1469U 27 2
    w1469PrimeP w1469PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1469Complete : intervalExcluded 2 w1469U :=
  intervalExcluded_join _ _ _ _ w1468Complete w1469Window (by decide +kernel)
theorem gap_at_least_three_w1469 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1469U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1469Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1469PrimeQ
#print axioms w1469Window
#print axioms gap_at_least_three_w1469
end Erdos287
