module
public import W782
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w783P : Nat := 7710383819
def w783H : Nat := w783P^343
def w783N : Nat := 8*w783H
def w783Q : Nat := w783N+1
def w783U : Nat := 13590*(w783N/5000)
private theorem w783BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w783BasePrime72481 : Nat.Prime 72481 := by norm_num
private theorem w783BasePrime53189 : Nat.Prime 53189 := by norm_num
private theorem w783BasePrime7710383819 : Nat.Prime 7710383819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(72481,1),(53189,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w783BasePrime2 | exact w783BasePrime72481 | exact w783BasePrime53189
  · decide +kernel
theorem w783PrimeP : w783P.Prime := w783BasePrime7710383819
theorem w783PrimeQ : w783Q.Prime :=
  prime_power_pocklington_fast w783P 343 w783Q 2 w783PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w783Window : intervalExcluded (w783N+1) w783U :=
  prime_power_adjacent_window w783P 342 w783Q w783N w783U 21 2
    w783PrimeP w783PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w783Complete : intervalExcluded 2 w783U :=
  intervalExcluded_join _ _ _ _ w782Complete w783Window (by decide +kernel)
theorem gap_at_least_three_w783 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w783U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w783Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w783PrimeQ
#print axioms w783Window
#print axioms gap_at_least_three_w783
end Erdos287
