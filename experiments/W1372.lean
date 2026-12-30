module
public import W1371
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1372P : Nat := 14762277598583
def w1372H : Nat := w1372P^266
def w1372N : Nat := 2*w1372H
def w1372Q : Nat := w1372N-1
def w1372U : Nat := 13590*(w1372Q/5000)
private theorem w1372BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1372BasePrime577 : Nat.Prime 577 := by norm_num
private theorem w1372BasePrime2711 : Nat.Prime 2711 := by norm_num
private theorem w1372BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1372BasePrime271 : Nat.Prime 271 := by norm_num
private theorem w1372BasePrime1451 : Nat.Prime 1451 := by norm_num
private theorem w1372BasePrime4718653 : Nat.Prime 4718653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(271,1),(1451,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1372BasePrime2 | exact w1372BasePrime3 | exact w1372BasePrime271 | exact w1372BasePrime1451
  · decide +kernel
private theorem w1372BasePrime14762277598583 : Nat.Prime 14762277598583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(577,1),(2711,1),(4718653,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1372BasePrime2 | exact w1372BasePrime577 | exact w1372BasePrime2711 | exact w1372BasePrime4718653
  · decide +kernel
theorem w1372PrimeP : w1372P.Prime := w1372BasePrime14762277598583
theorem w1372PrimeQ : w1372Q.Prime :=
  companion_pair_pocklington w1372P 266 w1372Q w1372N 3 11639 w1372PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1372Window : intervalExcluded (w1372Q+1) w1372U :=
  prime_power_adjacent_window_both w1372Q 0 w1372P 265 w1372Q w1372U 2 5
    w1372PrimeQ w1372PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1372Complete : intervalExcluded 2 w1372U :=
  intervalExcluded_join _ _ _ _ w1371Complete w1372Window (by decide +kernel)
theorem gap_at_least_three_w1372 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1372U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1372Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1372PrimeQ
#print axioms w1372Window
#print axioms gap_at_least_three_w1372
end Erdos287
