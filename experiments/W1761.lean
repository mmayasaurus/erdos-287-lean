module
public import W1760
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1761P : Nat := 73328889871
def w1761H : Nat := w1761P^329
def w1761N : Nat := 6*w1761H
def w1761Q : Nat := w1761N+1
def w1761U : Nat := 13590*(w1761N/5000)
private theorem w1761BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1761BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1761BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1761BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1761BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1761BasePrime98011 : Nat.Prime 98011 := by norm_num
private theorem w1761BasePrime73328889871 : Nat.Prime 73328889871 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=23) (factorization:=[(2,1),(3,3),(5,1),(17,1),(163,1),(98011,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1761BasePrime2 | exact w1761BasePrime3 | exact w1761BasePrime5 | exact w1761BasePrime17 | exact w1761BasePrime163 | exact w1761BasePrime98011
  · decide +kernel
theorem w1761PrimeP : w1761P.Prime := w1761BasePrime73328889871
theorem w1761PrimeQ : w1761Q.Prime :=
  prime_power_pocklington_fast w1761P 329 w1761Q 2 w1761PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1761Window : intervalExcluded (w1761N+1) w1761U :=
  prime_power_adjacent_window w1761P 328 w1761Q w1761N w1761U 16 2
    w1761PrimeP w1761PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1761Complete : intervalExcluded 2 w1761U :=
  intervalExcluded_join _ _ _ _ w1760Complete w1761Window (by decide +kernel)
theorem gap_at_least_three_w1761 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1761U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1761Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1761PrimeQ
#print axioms w1761Window
#print axioms gap_at_least_three_w1761
end Erdos287
