module
public import W250
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w251P : Nat := 3241933
def w251H : Nat := w251P^506
def w251N : Nat := 6*w251H
def w251Q : Nat := w251N-1
def w251U : Nat := 13590*(w251Q/5000)
private theorem w251BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w251BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w251BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w251BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w251BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w251BasePrime3241933 : Nat.Prime 3241933 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(19,1),(59,1),(241,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w251BasePrime2 | exact w251BasePrime3 | exact w251BasePrime19 | exact w251BasePrime59 | exact w251BasePrime241
  · decide +kernel
theorem w251PrimeP : w251P.Prime := w251BasePrime3241933
theorem w251PrimeQ : w251Q.Prime :=
  companion_pair_pocklington w251P 506 w251Q w251N 3 10948 w251PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w251Window : intervalExcluded (w251Q+1) w251U :=
  prime_power_adjacent_window_both w251Q 0 w251P 505 w251Q w251U 2 16
    w251PrimeQ w251PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w251Complete : intervalExcluded 2 w251U :=
  intervalExcluded_join _ _ _ _ w250Complete w251Window (by decide +kernel)
theorem gap_at_least_three_w251 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w251U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w251Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w251PrimeQ
#print axioms w251Window
#print axioms gap_at_least_three_w251
end Erdos287
