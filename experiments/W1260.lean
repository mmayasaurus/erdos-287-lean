module
public import W1259
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1260P : Nat := 24768883
def w1260H : Nat := w1260P^471
def w1260N : Nat := 4*w1260H
def w1260Q : Nat := w1260N+1
def w1260U : Nat := 13590*(w1260N/5000)
private theorem w1260BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1260BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1260BasePrime458683 : Nat.Prime 458683 := by norm_num
private theorem w1260BasePrime24768883 : Nat.Prime 24768883 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(458683,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1260BasePrime2 | exact w1260BasePrime3 | exact w1260BasePrime458683
  · decide +kernel
theorem w1260PrimeP : w1260P.Prime := w1260BasePrime24768883
theorem w1260PrimeQ : w1260Q.Prime :=
  prime_power_pocklington_fast w1260P 471 w1260Q 2 w1260PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1260Window : intervalExcluded (w1260N+1) w1260U :=
  prime_power_adjacent_window w1260P 470 w1260Q w1260N w1260U 10 2
    w1260PrimeP w1260PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1260Complete : intervalExcluded 2 w1260U :=
  intervalExcluded_join _ _ _ _ w1259Complete w1260Window (by decide +kernel)
theorem gap_at_least_three_w1260 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1260U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1260Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1260PrimeQ
#print axioms w1260Window
#print axioms gap_at_least_three_w1260
end Erdos287
