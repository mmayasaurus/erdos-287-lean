module
public import W1218
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1219P : Nat := 2346826331
def w1219H : Nat := w1219P^371
def w1219N : Nat := 2*w1219H
def w1219Q : Nat := w1219N+1
def w1219U : Nat := 13590*(w1219N/5000)
private theorem w1219BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1219BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1219BasePrime577 : Nat.Prime 577 := by norm_num
private theorem w1219BasePrime406729 : Nat.Prime 406729 := by norm_num
private theorem w1219BasePrime2346826331 : Nat.Prime 2346826331 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(577,1),(406729,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1219BasePrime2 | exact w1219BasePrime5 | exact w1219BasePrime577 | exact w1219BasePrime406729
  · decide +kernel
theorem w1219PrimeP : w1219P.Prime := w1219BasePrime2346826331
theorem w1219PrimeQ : w1219Q.Prime :=
  prime_power_pocklington_fast w1219P 371 w1219Q 2 w1219PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1219Window : intervalExcluded (w1219N+1) w1219U :=
  prime_power_adjacent_window w1219P 370 w1219Q w1219N w1219U 5 2
    w1219PrimeP w1219PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1219Complete : intervalExcluded 2 w1219U :=
  intervalExcluded_join _ _ _ _ w1218Complete w1219Window (by decide +kernel)
theorem gap_at_least_three_w1219 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1219U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1219Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1219PrimeQ
#print axioms w1219Window
#print axioms gap_at_least_three_w1219
end Erdos287
