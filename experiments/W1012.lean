module
public import W1011
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1012P : Nat := 26049460007
def w1012H : Nat := w1012P^330
def w1012N : Nat := 2*w1012H
def w1012Q : Nat := w1012N-1
def w1012U : Nat := 13590*(w1012Q/5000)
private theorem w1012BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1012BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w1012BasePrime2819 : Nat.Prime 2819 := by norm_num
private theorem w1012BasePrime20719 : Nat.Prime 20719 := by norm_num
private theorem w1012BasePrime26049460007 : Nat.Prime 26049460007 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(223,1),(2819,1),(20719,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1012BasePrime2 | exact w1012BasePrime223 | exact w1012BasePrime2819 | exact w1012BasePrime20719
  · decide +kernel
theorem w1012PrimeP : w1012P.Prime := w1012BasePrime26049460007
theorem w1012PrimeQ : w1012Q.Prime :=
  companion_pair_pocklington w1012P 330 w1012Q w1012N 3 11421 w1012PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1012Window : intervalExcluded (w1012Q+1) w1012U :=
  prime_power_adjacent_window_both w1012Q 0 w1012P 329 w1012Q w1012U 2 5
    w1012PrimeQ w1012PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1012Complete : intervalExcluded 2 w1012U :=
  intervalExcluded_join _ _ _ _ w1011Complete w1012Window (by decide +kernel)
theorem gap_at_least_three_w1012 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1012U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1012Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1012PrimeQ
#print axioms w1012Window
#print axioms gap_at_least_three_w1012
end Erdos287
