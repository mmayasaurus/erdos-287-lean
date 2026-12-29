module
public import W1240
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1241P : Nat := 2416739762743
def w1241H : Nat := w1241P^281
def w1241N : Nat := 4*w1241H
def w1241Q : Nat := w1241N+1
def w1241U : Nat := 13590*(w1241N/5000)
private theorem w1241BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1241BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1241BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1241BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1241BasePrime8209 : Nat.Prime 8209 := by norm_num
private theorem w1241BasePrime62987 : Nat.Prime 62987 := by norm_num
private theorem w1241BasePrime2416739762743 : Nat.Prime 2416739762743 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(19,1),(41,1),(8209,1),(62987,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1241BasePrime2 | exact w1241BasePrime3 | exact w1241BasePrime19 | exact w1241BasePrime41 | exact w1241BasePrime8209 | exact w1241BasePrime62987
  · decide +kernel
theorem w1241PrimeP : w1241P.Prime := w1241BasePrime2416739762743
theorem w1241PrimeQ : w1241Q.Prime :=
  prime_power_pocklington_fast w1241P 281 w1241Q 2 w1241PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1241Window : intervalExcluded (w1241N+1) w1241U :=
  prime_power_adjacent_window w1241P 280 w1241Q w1241N w1241U 10 2
    w1241PrimeP w1241PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1241Complete : intervalExcluded 2 w1241U :=
  intervalExcluded_join _ _ _ _ w1240Complete w1241Window (by decide +kernel)
theorem gap_at_least_three_w1241 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1241U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1241Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1241PrimeQ
#print axioms w1241Window
#print axioms gap_at_least_three_w1241
end Erdos287
