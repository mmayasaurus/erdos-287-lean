module
public import W1037
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1038P : Nat := 16322099837
def w1038H : Nat := w1038P^337
def w1038N : Nat := 8*w1038H
def w1038Q : Nat := w1038N+1
def w1038U : Nat := 13590*(w1038N/5000)
private theorem w1038BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1038BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1038BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1038BasePrime577 : Nat.Prime 577 := by norm_num
private theorem w1038BasePrime601 : Nat.Prime 601 := by norm_num
private theorem w1038BasePrime16322099837 : Nat.Prime 16322099837 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(41,2),(577,1),(601,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1038BasePrime2 | exact w1038BasePrime7 | exact w1038BasePrime41 | exact w1038BasePrime577 | exact w1038BasePrime601
  · decide +kernel
theorem w1038PrimeP : w1038P.Prime := w1038BasePrime16322099837
theorem w1038PrimeQ : w1038Q.Prime :=
  prime_power_pocklington_fast w1038P 337 w1038Q 2 w1038PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1038Window : intervalExcluded (w1038N+1) w1038U :=
  prime_power_adjacent_window w1038P 336 w1038Q w1038N w1038U 21 2
    w1038PrimeP w1038PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1038Complete : intervalExcluded 2 w1038U :=
  intervalExcluded_join _ _ _ _ w1037Complete w1038Window (by decide +kernel)
theorem gap_at_least_three_w1038 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1038U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1038Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1038PrimeQ
#print axioms w1038Window
#print axioms gap_at_least_three_w1038
end Erdos287
