module
public import W288
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w289P : Nat := 2259995923
def w289H : Nat := w289P^353
def w289N : Nat := 6*w289H
def w289Q : Nat := w289N-1
def w289U : Nat := 13590*(w289Q/5000)
private theorem w289BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w289BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w289BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w289BasePrime1493 : Nat.Prime 1493 := by norm_num
private theorem w289BasePrime125555329 : Nat.Prime 125555329 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,7),(3,2),(73,1),(1493,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w289BasePrime2 | exact w289BasePrime3 | exact w289BasePrime73 | exact w289BasePrime1493
  · decide +kernel
private theorem w289BasePrime2259995923 : Nat.Prime 2259995923 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(125555329,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w289BasePrime2 | exact w289BasePrime3 | exact w289BasePrime125555329
  · decide +kernel
theorem w289PrimeP : w289P.Prime := w289BasePrime2259995923
theorem w289PrimeQ : w289Q.Prime :=
  companion_pair_pocklington w289P 353 w289Q w289N 3 10973 w289PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w289Window : intervalExcluded (w289Q+1) w289U :=
  prime_power_adjacent_window_both w289Q 0 w289P 352 w289Q w289U 2 16
    w289PrimeQ w289PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w289Complete : intervalExcluded 2 w289U :=
  intervalExcluded_join _ _ _ _ w288Complete w289Window (by decide +kernel)
theorem gap_at_least_three_w289 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w289U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w289Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w289PrimeQ
#print axioms w289Window
#print axioms gap_at_least_three_w289
end Erdos287
