module
public import W823
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w824P : Nat := 16292190127
def w824H : Nat := w824P^333
def w824N : Nat := 4*w824H
def w824Q : Nat := w824N+1
def w824U : Nat := 13590*(w824N/5000)
private theorem w824BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w824BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w824BasePrime5231 : Nat.Prime 5231 := by norm_num
private theorem w824BasePrime519091 : Nat.Prime 519091 := by norm_num
private theorem w824BasePrime16292190127 : Nat.Prime 16292190127 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5231,1),(519091,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w824BasePrime2 | exact w824BasePrime3 | exact w824BasePrime5231 | exact w824BasePrime519091
  · decide +kernel
theorem w824PrimeP : w824P.Prime := w824BasePrime16292190127
theorem w824PrimeQ : w824Q.Prime :=
  prime_power_pocklington_fast w824P 333 w824Q 2 w824PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w824Window : intervalExcluded (w824N+1) w824U :=
  prime_power_adjacent_window w824P 332 w824Q w824N w824U 10 2
    w824PrimeP w824PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w824Complete : intervalExcluded 2 w824U :=
  intervalExcluded_join _ _ _ _ w823Complete w824Window (by decide +kernel)
theorem gap_at_least_three_w824 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w824U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w824Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w824PrimeQ
#print axioms w824Window
#print axioms gap_at_least_three_w824
end Erdos287
