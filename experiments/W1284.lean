module
public import W1283
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1284P : Nat := 9697603
def w1284H : Nat := w1284P^499
def w1284N : Nat := 6*w1284H
def w1284Q : Nat := w1284N+1
def w1284U : Nat := 13590*(w1284N/5000)
private theorem w1284BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1284BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1284BasePrime311 : Nat.Prime 311 := by norm_num
private theorem w1284BasePrime5197 : Nat.Prime 5197 := by norm_num
private theorem w1284BasePrime9697603 : Nat.Prime 9697603 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(311,1),(5197,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1284BasePrime2 | exact w1284BasePrime3 | exact w1284BasePrime311 | exact w1284BasePrime5197
  · decide +kernel
theorem w1284PrimeP : w1284P.Prime := w1284BasePrime9697603
theorem w1284PrimeQ : w1284Q.Prime :=
  prime_power_pocklington_fast w1284P 499 w1284Q 2 w1284PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1284Window : intervalExcluded (w1284N+1) w1284U :=
  prime_power_adjacent_window w1284P 498 w1284Q w1284N w1284U 16 2
    w1284PrimeP w1284PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1284Complete : intervalExcluded 2 w1284U :=
  intervalExcluded_join _ _ _ _ w1283Complete w1284Window (by decide +kernel)
theorem gap_at_least_three_w1284 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1284U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1284Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1284PrimeQ
#print axioms w1284Window
#print axioms gap_at_least_three_w1284
end Erdos287
