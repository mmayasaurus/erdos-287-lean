module
public import W1427
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1428P : Nat := 72378067
def w1428H : Nat := w1428P^447
def w1428N : Nat := 4*w1428H
def w1428Q : Nat := w1428N+1
def w1428U : Nat := 13590*(w1428N/5000)
private theorem w1428BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1428BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1428BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1428BasePrime419 : Nat.Prime 419 := by norm_num
private theorem w1428BasePrime2879 : Nat.Prime 2879 := by norm_num
private theorem w1428BasePrime12063011 : Nat.Prime 12063011 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(419,1),(2879,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1428BasePrime2 | exact w1428BasePrime5 | exact w1428BasePrime419 | exact w1428BasePrime2879
  · decide +kernel
private theorem w1428BasePrime72378067 : Nat.Prime 72378067 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(12063011,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1428BasePrime2 | exact w1428BasePrime3 | exact w1428BasePrime12063011
  · decide +kernel
theorem w1428PrimeP : w1428P.Prime := w1428BasePrime72378067
theorem w1428PrimeQ : w1428Q.Prime :=
  prime_power_pocklington_fast w1428P 447 w1428Q 2 w1428PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1428Window : intervalExcluded (w1428N+1) w1428U :=
  prime_power_adjacent_window w1428P 446 w1428Q w1428N w1428U 10 2
    w1428PrimeP w1428PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1428Complete : intervalExcluded 2 w1428U :=
  intervalExcluded_join _ _ _ _ w1427Complete w1428Window (by decide +kernel)
theorem gap_at_least_three_w1428 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1428U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1428Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1428PrimeQ
#print axioms w1428Window
#print axioms gap_at_least_three_w1428
end Erdos287
