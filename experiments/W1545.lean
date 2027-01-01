module
public import W1544
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1545P : Nat := 70995203
def w1545H : Nat := w1545P^450
def w1545N : Nat := 4*w1545H
def w1545Q : Nat := w1545N+1
def w1545U : Nat := 13590*(w1545N/5000)
private theorem w1545BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1545BasePrime6553 : Nat.Prime 6553 := by norm_num
private theorem w1545BasePrime5417 : Nat.Prime 5417 := by norm_num
private theorem w1545BasePrime70995203 : Nat.Prime 70995203 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(6553,1),(5417,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1545BasePrime2 | exact w1545BasePrime6553 | exact w1545BasePrime5417
  · decide +kernel
theorem w1545PrimeP : w1545P.Prime := w1545BasePrime70995203
theorem w1545PrimeQ : w1545Q.Prime :=
  prime_power_pocklington_fast w1545P 450 w1545Q 2 w1545PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1545Window : intervalExcluded (w1545N+1) w1545U :=
  prime_power_adjacent_window w1545P 449 w1545Q w1545N w1545U 10 2
    w1545PrimeP w1545PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1545Complete : intervalExcluded 2 w1545U :=
  intervalExcluded_join _ _ _ _ w1544Complete w1545Window (by decide +kernel)
theorem gap_at_least_three_w1545 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1545U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1545Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1545PrimeQ
#print axioms w1545Window
#print axioms gap_at_least_three_w1545
end Erdos287
