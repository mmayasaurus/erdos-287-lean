module
public import W291
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w292P : Nat := 1589679071
def w292H : Nat := w292P^359
def w292N : Nat := 2*w292H
def w292Q : Nat := w292N+1
def w292U : Nat := 13590*(w292N/5000)
private theorem w292BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w292BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w292BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w292BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w292BasePrime229 : Nat.Prime 229 := by norm_num
private theorem w292BasePrime457 : Nat.Prime 457 := by norm_num
private theorem w292BasePrime1589679071 : Nat.Prime 1589679071 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(5,1),(7,2),(31,1),(229,1),(457,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w292BasePrime2 | exact w292BasePrime5 | exact w292BasePrime7 | exact w292BasePrime31 | exact w292BasePrime229 | exact w292BasePrime457
  · decide +kernel
theorem w292PrimeP : w292P.Prime := w292BasePrime1589679071
theorem w292PrimeQ : w292Q.Prime :=
  prime_power_pocklington_fast w292P 359 w292Q 2 w292PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w292Window : intervalExcluded (w292N+1) w292U :=
  prime_power_adjacent_window w292P 358 w292Q w292N w292U 5 2
    w292PrimeP w292PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w292Complete : intervalExcluded 2 w292U :=
  intervalExcluded_join _ _ _ _ w291Complete w292Window (by decide +kernel)
theorem gap_at_least_three_w292 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w292U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w292Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w292PrimeQ
#print axioms w292Window
#print axioms gap_at_least_three_w292
end Erdos287
