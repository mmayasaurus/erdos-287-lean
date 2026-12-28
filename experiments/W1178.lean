module
public import W1177
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1178P : Nat := 971309923
def w1178H : Nat := w1178P^386
def w1178N : Nat := 4*w1178H
def w1178Q : Nat := w1178N+1
def w1178U : Nat := 13590*(w1178N/5000)
private theorem w1178BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1178BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1178BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1178BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1178BasePrime29671 : Nat.Prime 29671 := by norm_num
private theorem w1178BasePrime14716817 : Nat.Prime 14716817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(31,1),(29671,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1178BasePrime2 | exact w1178BasePrime31 | exact w1178BasePrime29671
  · decide +kernel
private theorem w1178BasePrime971309923 : Nat.Prime 971309923 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(14716817,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1178BasePrime2 | exact w1178BasePrime3 | exact w1178BasePrime11 | exact w1178BasePrime14716817
  · decide +kernel
theorem w1178PrimeP : w1178P.Prime := w1178BasePrime971309923
theorem w1178PrimeQ : w1178Q.Prime :=
  prime_power_pocklington_fast w1178P 386 w1178Q 2 w1178PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1178Window : intervalExcluded (w1178N+1) w1178U :=
  prime_power_adjacent_window w1178P 385 w1178Q w1178N w1178U 10 2
    w1178PrimeP w1178PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1178Complete : intervalExcluded 2 w1178U :=
  intervalExcluded_join _ _ _ _ w1177Complete w1178Window (by decide +kernel)
theorem gap_at_least_three_w1178 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1178U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1178Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1178PrimeQ
#print axioms w1178Window
#print axioms gap_at_least_three_w1178
end Erdos287
