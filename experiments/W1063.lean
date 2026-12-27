module
public import W1062
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1063P : Nat := 356403191
def w1063H : Nat := w1063P^403
def w1063N : Nat := 2*w1063H
def w1063Q : Nat := w1063N+1
def w1063U : Nat := 13590*(w1063N/5000)
private theorem w1063BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1063BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1063BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1063BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1063BasePrime249233 : Nat.Prime 249233 := by norm_num
private theorem w1063BasePrime356403191 : Nat.Prime 356403191 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(11,1),(13,1),(249233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1063BasePrime2 | exact w1063BasePrime5 | exact w1063BasePrime11 | exact w1063BasePrime13 | exact w1063BasePrime249233
  · decide +kernel
theorem w1063PrimeP : w1063P.Prime := w1063BasePrime356403191
theorem w1063PrimeQ : w1063Q.Prime :=
  prime_power_pocklington_fast w1063P 403 w1063Q 2 w1063PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1063Window : intervalExcluded (w1063N+1) w1063U :=
  prime_power_adjacent_window w1063P 402 w1063Q w1063N w1063U 5 2
    w1063PrimeP w1063PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1063Complete : intervalExcluded 2 w1063U :=
  intervalExcluded_join _ _ _ _ w1062Complete w1063Window (by decide +kernel)
theorem gap_at_least_three_w1063 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1063U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1063Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1063PrimeQ
#print axioms w1063Window
#print axioms gap_at_least_three_w1063
end Erdos287
