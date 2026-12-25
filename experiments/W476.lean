module
public import W475
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w476P : Nat := 3378643
def w476H : Nat := w476P^511
def w476N : Nat := 4*w476H
def w476Q : Nat := w476N+1
def w476U : Nat := 13590*(w476N/5000)
private theorem w476BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w476BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w476BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w476BasePrime11981 : Nat.Prime 11981 := by norm_num
private theorem w476BasePrime3378643 : Nat.Prime 3378643 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(47,1),(11981,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w476BasePrime2 | exact w476BasePrime3 | exact w476BasePrime47 | exact w476BasePrime11981
  · decide +kernel
theorem w476PrimeP : w476P.Prime := w476BasePrime3378643
theorem w476PrimeQ : w476Q.Prime :=
  prime_power_pocklington_fast w476P 511 w476Q 2 w476PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w476Window : intervalExcluded (w476N+1) w476U :=
  prime_power_adjacent_window w476P 510 w476Q w476N w476U 10 2
    w476PrimeP w476PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w476Complete : intervalExcluded 2 w476U :=
  intervalExcluded_join _ _ _ _ w475Complete w476Window (by decide +kernel)
theorem gap_at_least_three_w476 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w476U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w476Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w476PrimeQ
#print axioms w476Window
#print axioms gap_at_least_three_w476
end Erdos287
