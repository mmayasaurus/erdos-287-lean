module
public import W658
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w659P : Nat := 1206972724583
def w659H : Nat := w659P^279
def w659N : Nat := 4*w659H
def w659Q : Nat := w659N-1
def w659U : Nat := 13590*(w659Q/5000)
private theorem w659BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w659BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w659BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w659BasePrime607 : Nat.Prime 607 := by norm_num
private theorem w659BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w659BasePrime338167 : Nat.Prime 338167 := by norm_num
private theorem w659BasePrime2029003 : Nat.Prime 2029003 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(338167,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w659BasePrime2 | exact w659BasePrime3 | exact w659BasePrime338167
  · decide +kernel
private theorem w659BasePrime603486362291 : Nat.Prime 603486362291 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,2),(607,1),(2029003,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w659BasePrime2 | exact w659BasePrime5 | exact w659BasePrime7 | exact w659BasePrime607 | exact w659BasePrime2029003
  · decide +kernel
private theorem w659BasePrime1206972724583 : Nat.Prime 1206972724583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(603486362291,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w659BasePrime2 | exact w659BasePrime603486362291
  · decide +kernel
theorem w659PrimeP : w659P.Prime := w659BasePrime1206972724583
theorem w659PrimeQ : w659Q.Prime :=
  companion_pair_pocklington w659P 279 w659Q w659N 3 11201 w659PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w659Window : intervalExcluded (w659Q+1) w659U :=
  prime_power_adjacent_window_both w659Q 0 w659P 278 w659Q w659U 2 10
    w659PrimeQ w659PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w659Complete : intervalExcluded 2 w659U :=
  intervalExcluded_join _ _ _ _ w658Complete w659Window (by decide +kernel)
theorem gap_at_least_three_w659 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w659U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w659Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w659PrimeQ
#print axioms w659Window
#print axioms gap_at_least_three_w659
end Erdos287
