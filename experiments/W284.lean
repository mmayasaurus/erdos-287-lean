module
public import W283
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w284P : Nat := 1572311683
def w284H : Nat := w284P^359
def w284N : Nat := 4*w284H
def w284Q : Nat := w284N+1
def w284U : Nat := 13590*(w284N/5000)
private theorem w284BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w284BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w284BasePrime2347 : Nat.Prime 2347 := by norm_num
private theorem w284BasePrime6203 : Nat.Prime 6203 := by norm_num
private theorem w284BasePrime29116883 : Nat.Prime 29116883 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(2347,1),(6203,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w284BasePrime2 | exact w284BasePrime2347 | exact w284BasePrime6203
  · decide +kernel
private theorem w284BasePrime1572311683 : Nat.Prime 1572311683 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,3),(29116883,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w284BasePrime2 | exact w284BasePrime3 | exact w284BasePrime29116883
  · decide +kernel
theorem w284PrimeP : w284P.Prime := w284BasePrime1572311683
theorem w284PrimeQ : w284Q.Prime :=
  prime_power_pocklington_fast w284P 359 w284Q 2 w284PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w284Window : intervalExcluded (w284N+1) w284U :=
  prime_power_adjacent_window w284P 358 w284Q w284N w284U 10 2
    w284PrimeP w284PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w284Complete : intervalExcluded 2 w284U :=
  intervalExcluded_join _ _ _ _ w283Complete w284Window (by decide +kernel)
theorem gap_at_least_three_w284 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w284U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w284Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w284PrimeQ
#print axioms w284Window
#print axioms gap_at_least_three_w284
end Erdos287
