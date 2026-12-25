module
public import W346
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w347P : Nat := 28432083367
def w347H : Nat := w347P^317
def w347N : Nat := 6*w347H
def w347Q : Nat := w347N+1
def w347U : Nat := 13590*(w347N/5000)
private theorem w347BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w347BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w347BasePrime13921 : Nat.Prime 13921 := by norm_num
private theorem w347BasePrime18911 : Nat.Prime 18911 := by norm_num
private theorem w347BasePrime1579560187 : Nat.Prime 1579560187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(13921,1),(18911,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w347BasePrime2 | exact w347BasePrime3 | exact w347BasePrime13921 | exact w347BasePrime18911
  · decide +kernel
private theorem w347BasePrime28432083367 : Nat.Prime 28432083367 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,2),(1579560187,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w347BasePrime2 | exact w347BasePrime3 | exact w347BasePrime1579560187
  · decide +kernel
theorem w347PrimeP : w347P.Prime := w347BasePrime28432083367
theorem w347PrimeQ : w347Q.Prime :=
  prime_power_pocklington_fast w347P 317 w347Q 2 w347PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w347Window : intervalExcluded (w347N+1) w347U :=
  prime_power_adjacent_window w347P 316 w347Q w347N w347U 16 2
    w347PrimeP w347PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w347Complete : intervalExcluded 2 w347U :=
  intervalExcluded_join _ _ _ _ w346Complete w347Window (by decide +kernel)
theorem gap_at_least_three_w347 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w347U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w347Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w347PrimeQ
#print axioms w347Window
#print axioms gap_at_least_three_w347
end Erdos287
