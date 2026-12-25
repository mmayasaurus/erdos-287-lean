module
public import W360
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w361P : Nat := 506096287
def w361H : Nat := w361P^381
def w361N : Nat := 4*w361H
def w361Q : Nat := w361N+1
def w361U : Nat := 13590*(w361N/5000)
private theorem w361BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w361BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w361BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w361BasePrime491 : Nat.Prime 491 := by norm_num
private theorem w361BasePrime4643 : Nat.Prime 4643 := by norm_num
private theorem w361BasePrime506096287 : Nat.Prime 506096287 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(37,1),(491,1),(4643,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w361BasePrime2 | exact w361BasePrime3 | exact w361BasePrime37 | exact w361BasePrime491 | exact w361BasePrime4643
  · decide +kernel
theorem w361PrimeP : w361P.Prime := w361BasePrime506096287
theorem w361PrimeQ : w361Q.Prime :=
  prime_power_pocklington_fast w361P 381 w361Q 2 w361PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w361Window : intervalExcluded (w361N+1) w361U :=
  prime_power_adjacent_window w361P 380 w361Q w361N w361U 10 2
    w361PrimeP w361PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w361Complete : intervalExcluded 2 w361U :=
  intervalExcluded_join _ _ _ _ w360Complete w361Window (by decide +kernel)
theorem gap_at_least_three_w361 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w361U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w361Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w361PrimeQ
#print axioms w361Window
#print axioms gap_at_least_three_w361
end Erdos287
