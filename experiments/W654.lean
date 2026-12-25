module
public import W653
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w654P : Nat := 1917120703
def w654H : Nat := w654P^363
def w654N : Nat := 4*w654H
def w654Q : Nat := w654N+1
def w654U : Nat := 13590*(w654N/5000)
private theorem w654BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w654BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w654BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w654BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w654BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w654BasePrime116741 : Nat.Prime 116741 := by norm_num
private theorem w654BasePrime1917120703 : Nat.Prime 1917120703 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(17,1),(23,1),(116741,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w654BasePrime2 | exact w654BasePrime3 | exact w654BasePrime7 | exact w654BasePrime17 | exact w654BasePrime23 | exact w654BasePrime116741
  · decide +kernel
theorem w654PrimeP : w654P.Prime := w654BasePrime1917120703
theorem w654PrimeQ : w654Q.Prime :=
  prime_power_pocklington_fast w654P 363 w654Q 2 w654PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w654Window : intervalExcluded (w654N+1) w654U :=
  prime_power_adjacent_window w654P 362 w654Q w654N w654U 10 2
    w654PrimeP w654PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w654Complete : intervalExcluded 2 w654U :=
  intervalExcluded_join _ _ _ _ w653Complete w654Window (by decide +kernel)
theorem gap_at_least_three_w654 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w654U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w654Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w654PrimeQ
#print axioms w654Window
#print axioms gap_at_least_three_w654
end Erdos287
