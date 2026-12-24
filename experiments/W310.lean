module
public import W309
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w310P : Nat := 5184775759159
def w310H : Nat := w310P^260
def w310N : Nat := 8*w310H
def w310Q : Nat := w310N-1
def w310U : Nat := 13590*(w310Q/5000)
private theorem w310BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w310BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w310BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w310BasePrime307969 : Nat.Prime 307969 := by norm_num
private theorem w310BasePrime6827 : Nat.Prime 6827 := by norm_num
private theorem w310BasePrime5184775759159 : Nat.Prime 5184775759159 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(137,1),(307969,1),(6827,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w310BasePrime2 | exact w310BasePrime3 | exact w310BasePrime137 | exact w310BasePrime307969 | exact w310BasePrime6827
  · decide +kernel
theorem w310PrimeP : w310P.Prime := w310BasePrime5184775759159
theorem w310PrimeQ : w310Q.Prime :=
  companion_pair_pocklington w310P 260 w310Q w310N 3 10986 w310PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w310Window : intervalExcluded (w310Q+1) w310U :=
  prime_power_adjacent_window_both w310Q 0 w310P 259 w310Q w310U 2 21
    w310PrimeQ w310PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w310Complete : intervalExcluded 2 w310U :=
  intervalExcluded_join _ _ _ _ w309Complete w310Window (by decide +kernel)
theorem gap_at_least_three_w310 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w310U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w310Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w310PrimeQ
#print axioms w310Window
#print axioms gap_at_least_three_w310
end Erdos287
