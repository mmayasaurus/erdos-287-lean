module
public import W218
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w219P : Nat := 6136794800537
def w219H : Nat := w219P^257
def w219N : Nat := 8*w219H
def w219Q : Nat := w219N+1
def w219U : Nat := 13590*(w219N/5000)
private theorem w219BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w219BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w219BasePrime293 : Nat.Prime 293 := by norm_num
private theorem w219BasePrime1619 : Nat.Prime 1619 := by norm_num
private theorem w219BasePrime37607 : Nat.Prime 37607 := by norm_num
private theorem w219BasePrime6136794800537 : Nat.Prime 6136794800537 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(43,1),(293,1),(1619,1),(37607,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w219BasePrime2 | exact w219BasePrime43 | exact w219BasePrime293 | exact w219BasePrime1619 | exact w219BasePrime37607
  · decide +kernel
theorem w219PrimeP : w219P.Prime := w219BasePrime6136794800537
theorem w219PrimeQ : w219Q.Prime :=
  prime_power_pocklington_fast w219P 257 w219Q 2 w219PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w219Window : intervalExcluded (w219N+1) w219U :=
  prime_power_adjacent_window w219P 256 w219Q w219N w219U 21 2
    w219PrimeP w219PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w219Complete : intervalExcluded 2 w219U :=
  intervalExcluded_join _ _ _ _ w218Complete w219Window (by decide +kernel)
theorem gap_at_least_three_w219 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w219U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w219Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w219PrimeQ
#print axioms w219Window
#print axioms gap_at_least_three_w219
end Erdos287
