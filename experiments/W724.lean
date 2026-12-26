module
public import W723
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w724P : Nat := 11852209
def w724H : Nat := w724P^478
def w724N : Nat := 6*w724H
def w724Q : Nat := w724N+1
def w724U : Nat := 13590*(w724N/5000)
private theorem w724BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w724BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w724BasePrime82307 : Nat.Prime 82307 := by norm_num
private theorem w724BasePrime11852209 : Nat.Prime 11852209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,2),(82307,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w724BasePrime2 | exact w724BasePrime3 | exact w724BasePrime82307
  · decide +kernel
theorem w724PrimeP : w724P.Prime := w724BasePrime11852209
theorem w724PrimeQ : w724Q.Prime :=
  prime_power_pocklington_fast w724P 478 w724Q 2 w724PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w724Window : intervalExcluded (w724N+1) w724U :=
  prime_power_adjacent_window w724P 477 w724Q w724N w724U 16 2
    w724PrimeP w724PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w724Complete : intervalExcluded 2 w724U :=
  intervalExcluded_join _ _ _ _ w723Complete w724Window (by decide +kernel)
theorem gap_at_least_three_w724 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w724U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w724Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w724PrimeQ
#print axioms w724Window
#print axioms gap_at_least_three_w724
end Erdos287
