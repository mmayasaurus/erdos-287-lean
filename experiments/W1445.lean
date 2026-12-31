module
public import W1444
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1445P : Nat := 120521039
def w1445H : Nat := w1445P^435
def w1445N : Nat := 6*w1445H
def w1445Q : Nat := w1445N-1
def w1445U : Nat := 13590*(w1445Q/5000)
private theorem w1445BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1445BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1445BasePrime277 : Nat.Prime 277 := by norm_num
private theorem w1445BasePrime19777 : Nat.Prime 19777 := by norm_num
private theorem w1445BasePrime120521039 : Nat.Prime 120521039 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(11,1),(277,1),(19777,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1445BasePrime2 | exact w1445BasePrime11 | exact w1445BasePrime277 | exact w1445BasePrime19777
  · decide +kernel
theorem w1445PrimeP : w1445P.Prime := w1445BasePrime120521039
theorem w1445PrimeQ : w1445Q.Prime :=
  companion_pair_pocklington w1445P 435 w1445Q w1445N 3 11682 w1445PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1445Window : intervalExcluded (w1445Q+1) w1445U :=
  prime_power_adjacent_window_both w1445Q 0 w1445P 434 w1445Q w1445U 2 16
    w1445PrimeQ w1445PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1445Complete : intervalExcluded 2 w1445U :=
  intervalExcluded_join _ _ _ _ w1444Complete w1445Window (by decide +kernel)
theorem gap_at_least_three_w1445 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1445U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1445Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1445PrimeQ
#print axioms w1445Window
#print axioms gap_at_least_three_w1445
end Erdos287
