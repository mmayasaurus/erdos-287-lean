module
public import W1676
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1677P : Nat := 20698694711
def w1677H : Nat := w1677P^345
def w1677N : Nat := 2*w1677H
def w1677Q : Nat := w1677N+1
def w1677U : Nat := 13590*(w1677N/5000)
private theorem w1677BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1677BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1677BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1677BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w1677BasePrime286289 : Nat.Prime 286289 := by norm_num
private theorem w1677BasePrime2069869471 : Nat.Prime 2069869471 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(5,1),(241,1),(286289,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1677BasePrime2 | exact w1677BasePrime3 | exact w1677BasePrime5 | exact w1677BasePrime241 | exact w1677BasePrime286289
  · decide +kernel
private theorem w1677BasePrime20698694711 : Nat.Prime 20698694711 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(2069869471,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1677BasePrime2 | exact w1677BasePrime5 | exact w1677BasePrime2069869471
  · decide +kernel
theorem w1677PrimeP : w1677P.Prime := w1677BasePrime20698694711
theorem w1677PrimeQ : w1677Q.Prime :=
  prime_power_pocklington_fast w1677P 345 w1677Q 2 w1677PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1677Window : intervalExcluded (w1677N+1) w1677U :=
  prime_power_adjacent_window w1677P 344 w1677Q w1677N w1677U 5 2
    w1677PrimeP w1677PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1677Complete : intervalExcluded 2 w1677U :=
  intervalExcluded_join _ _ _ _ w1676Complete w1677Window (by decide +kernel)
theorem gap_at_least_three_w1677 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1677U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1677Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1677PrimeQ
#print axioms w1677Window
#print axioms gap_at_least_three_w1677
end Erdos287
