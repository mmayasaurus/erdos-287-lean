module
public import W536
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w537P : Nat := 1332415427087
def w537H : Nat := w537P^276
def w537N : Nat := 10*w537H
def w537Q : Nat := w537N+1
def w537U : Nat := 13590*(w537N/5000)
private theorem w537BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w537BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w537BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w537BasePrime283 : Nat.Prime 283 := by norm_num
private theorem w537BasePrime50543 : Nat.Prime 50543 := by norm_num
private theorem w537BasePrime28607339 : Nat.Prime 28607339 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(283,1),(50543,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w537BasePrime2 | exact w537BasePrime283 | exact w537BasePrime50543
  · decide +kernel
private theorem w537BasePrime228858713 : Nat.Prime 228858713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(28607339,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w537BasePrime2 | exact w537BasePrime28607339
  · decide +kernel
private theorem w537BasePrime1332415427087 : Nat.Prime 1332415427087 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(41,1),(71,1),(228858713,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w537BasePrime2 | exact w537BasePrime41 | exact w537BasePrime71 | exact w537BasePrime228858713
  · decide +kernel
theorem w537PrimeP : w537P.Prime := w537BasePrime1332415427087
theorem w537PrimeQ : w537Q.Prime :=
  prime_power_pocklington_fast w537P 276 w537Q 2 w537PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w537Window : intervalExcluded (w537N+1) w537U :=
  prime_power_adjacent_window w537P 275 w537Q w537N w537U 27 2
    w537PrimeP w537PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w537Complete : intervalExcluded 2 w537U :=
  intervalExcluded_join _ _ _ _ w536Complete w537Window (by decide +kernel)
theorem gap_at_least_three_w537 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w537U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w537Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w537PrimeQ
#print axioms w537Window
#print axioms gap_at_least_three_w537
end Erdos287
