module
public import W1372
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1373P : Nat := 263076767
def w1373H : Nat := w1373P^416
def w1373N : Nat := 6*w1373H
def w1373Q : Nat := w1373N+1
def w1373U : Nat := 13590*(w1373N/5000)
private theorem w1373BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1373BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1373BasePrime311 : Nat.Prime 311 := by norm_num
private theorem w1373BasePrime8999 : Nat.Prime 8999 := by norm_num
private theorem w1373BasePrime263076767 : Nat.Prime 263076767 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(47,1),(311,1),(8999,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1373BasePrime2 | exact w1373BasePrime47 | exact w1373BasePrime311 | exact w1373BasePrime8999
  · decide +kernel
theorem w1373PrimeP : w1373P.Prime := w1373BasePrime263076767
theorem w1373PrimeQ : w1373Q.Prime :=
  prime_power_pocklington_fast w1373P 416 w1373Q 2 w1373PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1373Window : intervalExcluded (w1373N+1) w1373U :=
  prime_power_adjacent_window w1373P 415 w1373Q w1373N w1373U 16 2
    w1373PrimeP w1373PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1373Complete : intervalExcluded 2 w1373U :=
  intervalExcluded_join _ _ _ _ w1372Complete w1373Window (by decide +kernel)
theorem gap_at_least_three_w1373 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1373U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1373Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1373PrimeQ
#print axioms w1373Window
#print axioms gap_at_least_three_w1373
end Erdos287
