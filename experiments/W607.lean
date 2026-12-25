module
public import W606
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w607P : Nat := 11730323037259
def w607H : Nat := w607P^257
def w607N : Nat := 10*w607H
def w607Q : Nat := w607N+1
def w607U : Nat := 13590*(w607N/5000)
private theorem w607BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w607BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w607BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w607BasePrime307 : Nat.Prime 307 := by norm_num
private theorem w607BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w607BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w607BasePrime11617 : Nat.Prime 11617 := by norm_num
private theorem w607BasePrime303250169 : Nat.Prime 303250169 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(251,1),(11617,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w607BasePrime2 | exact w607BasePrime13 | exact w607BasePrime251 | exact w607BasePrime11617
  · decide +kernel
private theorem w607BasePrime11730323037259 : Nat.Prime 11730323037259 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(7,1),(307,1),(303250169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w607BasePrime2 | exact w607BasePrime3 | exact w607BasePrime7 | exact w607BasePrime307 | exact w607BasePrime303250169
  · decide +kernel
theorem w607PrimeP : w607P.Prime := w607BasePrime11730323037259
theorem w607PrimeQ : w607Q.Prime :=
  prime_power_pocklington_fast w607P 257 w607Q 2 w607PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w607Window : intervalExcluded (w607N+1) w607U :=
  prime_power_adjacent_window w607P 256 w607Q w607N w607U 27 2
    w607PrimeP w607PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w607Complete : intervalExcluded 2 w607U :=
  intervalExcluded_join _ _ _ _ w606Complete w607Window (by decide +kernel)
theorem gap_at_least_three_w607 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w607U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w607Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w607PrimeQ
#print axioms w607Window
#print axioms gap_at_least_three_w607
end Erdos287
