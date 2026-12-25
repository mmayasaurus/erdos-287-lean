module
public import W579
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w580P : Nat := 6403862747819
def w580H : Nat := w580P^262
def w580N : Nat := 2*w580H
def w580Q : Nat := w580N-1
def w580U : Nat := 13590*(w580Q/5000)
private theorem w580BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w580BasePrime18211 : Nat.Prime 18211 := by norm_num
private theorem w580BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w580BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w580BasePrime385579 : Nat.Prime 385579 := by norm_num
private theorem w580BasePrime43956007 : Nat.Prime 43956007 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(19,1),(385579,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w580BasePrime2 | exact w580BasePrime3 | exact w580BasePrime19 | exact w580BasePrime385579
  · decide +kernel
private theorem w580BasePrime3201931373909 : Nat.Prime 3201931373909 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(18211,1),(43956007,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w580BasePrime2 | exact w580BasePrime18211 | exact w580BasePrime43956007
  · decide +kernel
private theorem w580BasePrime6403862747819 : Nat.Prime 6403862747819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3201931373909,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w580BasePrime2 | exact w580BasePrime3201931373909
  · decide +kernel
theorem w580PrimeP : w580P.Prime := w580BasePrime6403862747819
theorem w580PrimeQ : w580Q.Prime :=
  companion_pair_pocklington w580P 262 w580Q w580N 5 11149 w580PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w580Window : intervalExcluded (w580Q+1) w580U :=
  prime_power_adjacent_window_both w580Q 0 w580P 261 w580Q w580U 2 5
    w580PrimeQ w580PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w580Complete : intervalExcluded 2 w580U :=
  intervalExcluded_join _ _ _ _ w579Complete w580Window (by decide +kernel)
theorem gap_at_least_three_w580 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w580U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w580Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w580PrimeQ
#print axioms w580Window
#print axioms gap_at_least_three_w580
end Erdos287
