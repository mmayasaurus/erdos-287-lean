module
public import W677
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w678P : Nat := 228558310829
def w678H : Nat := w678P^297
def w678N : Nat := 2*w678H
def w678Q : Nat := w678N+1
def w678U : Nat := 13590*(w678N/5000)
private theorem w678BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w678BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w678BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w678BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w678BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w678BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w678BasePrime673 : Nat.Prime 673 := by norm_num
private theorem w678BasePrime1544312911 : Nat.Prime 1544312911 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,1),(5,1),(7,3),(223,1),(673,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w678BasePrime2 | exact w678BasePrime3 | exact w678BasePrime5 | exact w678BasePrime7 | exact w678BasePrime223 | exact w678BasePrime673
  · decide +kernel
private theorem w678BasePrime228558310829 : Nat.Prime 228558310829 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(37,1),(1544312911,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w678BasePrime2 | exact w678BasePrime37 | exact w678BasePrime1544312911
  · decide +kernel
theorem w678PrimeP : w678P.Prime := w678BasePrime228558310829
theorem w678PrimeQ : w678Q.Prime :=
  prime_power_pocklington_fast w678P 297 w678Q 2 w678PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w678Window : intervalExcluded (w678N+1) w678U :=
  prime_power_adjacent_window w678P 296 w678Q w678N w678U 5 2
    w678PrimeP w678PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w678Complete : intervalExcluded 2 w678U :=
  intervalExcluded_join _ _ _ _ w677Complete w678Window (by decide +kernel)
theorem gap_at_least_three_w678 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w678U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w678Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w678PrimeQ
#print axioms w678Window
#print axioms gap_at_least_three_w678
end Erdos287
