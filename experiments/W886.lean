module
public import W885
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w886P : Nat := 11773186521913
def w886H : Nat := w886P^261
def w886N : Nat := 6*w886H
def w886Q : Nat := w886N+1
def w886U : Nat := 13590*(w886N/5000)
private theorem w886BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w886BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w886BasePrime7933 : Nat.Prime 7933 := by norm_num
private theorem w886BasePrime381707 : Nat.Prime 381707 := by norm_num
private theorem w886BasePrime2290243 : Nat.Prime 2290243 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(381707,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w886BasePrime2 | exact w886BasePrime3 | exact w886BasePrime381707
  · decide +kernel
private theorem w886BasePrime11773186521913 : Nat.Prime 11773186521913 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,4),(7933,1),(2290243,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w886BasePrime2 | exact w886BasePrime3 | exact w886BasePrime7933 | exact w886BasePrime2290243
  · decide +kernel
theorem w886PrimeP : w886P.Prime := w886BasePrime11773186521913
theorem w886PrimeQ : w886Q.Prime :=
  prime_power_pocklington_fast w886P 261 w886Q 2 w886PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w886Window : intervalExcluded (w886N+1) w886U :=
  prime_power_adjacent_window w886P 260 w886Q w886N w886U 16 2
    w886PrimeP w886PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w886Complete : intervalExcluded 2 w886U :=
  intervalExcluded_join _ _ _ _ w885Complete w886Window (by decide +kernel)
theorem gap_at_least_three_w886 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w886U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w886Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w886PrimeQ
#print axioms w886Window
#print axioms gap_at_least_three_w886
end Erdos287
