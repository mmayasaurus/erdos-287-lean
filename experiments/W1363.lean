module
public import W1362
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1363P : Nat := 68491524788437
def w1363H : Nat := w1363P^253
def w1363N : Nat := 6*w1363H
def w1363Q : Nat := w1363N+1
def w1363U : Nat := 13590*(w1363N/5000)
private theorem w1363BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1363BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1363BasePrime151163 : Nat.Prime 151163 := by norm_num
private theorem w1363BasePrime87403 : Nat.Prime 87403 := by norm_num
private theorem w1363BasePrime105696797513 : Nat.Prime 105696797513 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(151163,1),(87403,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1363BasePrime2 | exact w1363BasePrime151163 | exact w1363BasePrime87403
  · decide +kernel
private theorem w1363BasePrime5707627065703 : Nat.Prime 5707627065703 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,3),(105696797513,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1363BasePrime2 | exact w1363BasePrime3 | exact w1363BasePrime105696797513
  · decide +kernel
private theorem w1363BasePrime68491524788437 : Nat.Prime 68491524788437 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5707627065703,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1363BasePrime2 | exact w1363BasePrime3 | exact w1363BasePrime5707627065703
  · decide +kernel
theorem w1363PrimeP : w1363P.Prime := w1363BasePrime68491524788437
theorem w1363PrimeQ : w1363Q.Prime :=
  prime_power_pocklington_fast w1363P 253 w1363Q 2 w1363PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1363Window : intervalExcluded (w1363N+1) w1363U :=
  prime_power_adjacent_window w1363P 252 w1363Q w1363N w1363U 16 2
    w1363PrimeP w1363PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1363Complete : intervalExcluded 2 w1363U :=
  intervalExcluded_join _ _ _ _ w1362Complete w1363Window (by decide +kernel)
theorem gap_at_least_three_w1363 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1363U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1363Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1363PrimeQ
#print axioms w1363Window
#print axioms gap_at_least_three_w1363
end Erdos287
