module
public import W954
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w955P : Nat := 10140133
def w955H : Nat := w955P^489
def w955N : Nat := 4*w955H
def w955Q : Nat := w955N+1
def w955U : Nat := 13590*(w955N/5000)
private theorem w955BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w955BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w955BasePrime491 : Nat.Prime 491 := by norm_num
private theorem w955BasePrime1721 : Nat.Prime 1721 := by norm_num
private theorem w955BasePrime10140133 : Nat.Prime 10140133 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(491,1),(1721,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w955BasePrime2 | exact w955BasePrime3 | exact w955BasePrime491 | exact w955BasePrime1721
  · decide +kernel
theorem w955PrimeP : w955P.Prime := w955BasePrime10140133
theorem w955PrimeQ : w955Q.Prime :=
  prime_power_pocklington_fast w955P 489 w955Q 2 w955PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w955Window : intervalExcluded (w955N+1) w955U :=
  prime_power_adjacent_window w955P 488 w955Q w955N w955U 10 2
    w955PrimeP w955PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w955Complete : intervalExcluded 2 w955U :=
  intervalExcluded_join _ _ _ _ w954Complete w955Window (by decide +kernel)
theorem gap_at_least_three_w955 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w955U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w955Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w955PrimeQ
#print axioms w955Window
#print axioms gap_at_least_three_w955
end Erdos287
