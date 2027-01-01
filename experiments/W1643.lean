module
public import W1642
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1643P : Nat := 4224185881
def w1643H : Nat := w1643P^369
def w1643N : Nat := 6*w1643H
def w1643Q : Nat := w1643N+1
def w1643U : Nat := 13590*(w1643N/5000)
private theorem w1643BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1643BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1643BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1643BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1643BasePrime482213 : Nat.Prime 482213 := by norm_num
private theorem w1643BasePrime4224185881 : Nat.Prime 4224185881 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(5,1),(73,1),(482213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1643BasePrime2 | exact w1643BasePrime3 | exact w1643BasePrime5 | exact w1643BasePrime73 | exact w1643BasePrime482213
  · decide +kernel
theorem w1643PrimeP : w1643P.Prime := w1643BasePrime4224185881
theorem w1643PrimeQ : w1643Q.Prime :=
  prime_power_pocklington_fast w1643P 369 w1643Q 2 w1643PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1643Window : intervalExcluded (w1643N+1) w1643U :=
  prime_power_adjacent_window w1643P 368 w1643Q w1643N w1643U 16 2
    w1643PrimeP w1643PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1643Complete : intervalExcluded 2 w1643U :=
  intervalExcluded_join _ _ _ _ w1642Complete w1643Window (by decide +kernel)
theorem gap_at_least_three_w1643 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1643U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1643Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1643PrimeQ
#print axioms w1643Window
#print axioms gap_at_least_three_w1643
end Erdos287
