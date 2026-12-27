module
public import W960
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w961P : Nat := 22631317
def w961H : Nat := w961P^466
def w961N : Nat := 4*w961H
def w961Q : Nat := w961N+1
def w961U : Nat := 13590*(w961N/5000)
private theorem w961BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w961BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w961BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w961BasePrime6883 : Nat.Prime 6883 := by norm_num
private theorem w961BasePrime1885943 : Nat.Prime 1885943 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(137,1),(6883,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w961BasePrime2 | exact w961BasePrime137 | exact w961BasePrime6883
  · decide +kernel
private theorem w961BasePrime22631317 : Nat.Prime 22631317 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(1885943,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w961BasePrime2 | exact w961BasePrime3 | exact w961BasePrime1885943
  · decide +kernel
theorem w961PrimeP : w961P.Prime := w961BasePrime22631317
theorem w961PrimeQ : w961Q.Prime :=
  prime_power_pocklington_fast w961P 466 w961Q 2 w961PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w961Window : intervalExcluded (w961N+1) w961U :=
  prime_power_adjacent_window w961P 465 w961Q w961N w961U 10 2
    w961PrimeP w961PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w961Complete : intervalExcluded 2 w961U :=
  intervalExcluded_join _ _ _ _ w960Complete w961Window (by decide +kernel)
theorem gap_at_least_three_w961 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w961U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w961Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w961PrimeQ
#print axioms w961Window
#print axioms gap_at_least_three_w961
end Erdos287
