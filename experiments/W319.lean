module
public import W318
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w319P : Nat := 163131650467
def w319H : Nat := w319P^295
def w319N : Nat := 8*w319H
def w319Q : Nat := w319N-1
def w319U : Nat := 13590*(w319Q/5000)
private theorem w319BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w319BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w319BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w319BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w319BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w319BasePrime338293 : Nat.Prime 338293 := by norm_num
private theorem w319BasePrime27188608411 : Nat.Prime 27188608411 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(5,1),(19,1),(47,1),(338293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w319BasePrime2 | exact w319BasePrime3 | exact w319BasePrime5 | exact w319BasePrime19 | exact w319BasePrime47 | exact w319BasePrime338293
  · decide +kernel
private theorem w319BasePrime163131650467 : Nat.Prime 163131650467 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(27188608411,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w319BasePrime2 | exact w319BasePrime3 | exact w319BasePrime27188608411
  · decide +kernel
theorem w319PrimeP : w319P.Prime := w319BasePrime163131650467
theorem w319PrimeQ : w319Q.Prime :=
  companion_pair_pocklington w319P 295 w319Q w319N 3 10992 w319PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w319Window : intervalExcluded (w319Q+1) w319U :=
  prime_power_adjacent_window_both w319Q 0 w319P 294 w319Q w319U 2 21
    w319PrimeQ w319PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w319Complete : intervalExcluded 2 w319U :=
  intervalExcluded_join _ _ _ _ w318Complete w319Window (by decide +kernel)
theorem gap_at_least_three_w319 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w319U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w319Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w319PrimeQ
#print axioms w319Window
#print axioms gap_at_least_three_w319
end Erdos287
