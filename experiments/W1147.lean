module
public import W1146
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1147P : Nat := 36211375267
def w1147H : Nat := w1147P^328
def w1147N : Nat := 6*w1147H
def w1147Q : Nat := w1147N+1
def w1147U : Nat := 13590*(w1147N/5000)
private theorem w1147BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1147BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1147BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1147BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1147BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1147BasePrime872269 : Nat.Prime 872269 := by norm_num
private theorem w1147BasePrime36211375267 : Nat.Prime 36211375267 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(11,1),(17,1),(37,1),(872269,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1147BasePrime2 | exact w1147BasePrime3 | exact w1147BasePrime11 | exact w1147BasePrime17 | exact w1147BasePrime37 | exact w1147BasePrime872269
  · decide +kernel
theorem w1147PrimeP : w1147P.Prime := w1147BasePrime36211375267
theorem w1147PrimeQ : w1147Q.Prime :=
  prime_power_pocklington_fast w1147P 328 w1147Q 2 w1147PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1147Window : intervalExcluded (w1147N+1) w1147U :=
  prime_power_adjacent_window w1147P 327 w1147Q w1147N w1147U 16 2
    w1147PrimeP w1147PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1147Complete : intervalExcluded 2 w1147U :=
  intervalExcluded_join _ _ _ _ w1146Complete w1147Window (by decide +kernel)
theorem gap_at_least_three_w1147 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1147U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1147Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1147PrimeQ
#print axioms w1147Window
#print axioms gap_at_least_three_w1147
end Erdos287
