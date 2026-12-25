module
public import W442
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w443P : Nat := 2978334066791
def w443H : Nat := w443P^267
def w443N : Nat := 2*w443H
def w443Q : Nat := w443N+1
def w443U : Nat := 13590*(w443N/5000)
private theorem w443BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w443BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w443BasePrime15583 : Nat.Prime 15583 := by norm_num
private theorem w443BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w443BasePrime796363 : Nat.Prime 796363 := by norm_num
private theorem w443BasePrime19112713 : Nat.Prime 19112713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(796363,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w443BasePrime2 | exact w443BasePrime3 | exact w443BasePrime796363
  · decide +kernel
private theorem w443BasePrime2978334066791 : Nat.Prime 2978334066791 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(15583,1),(19112713,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w443BasePrime2 | exact w443BasePrime5 | exact w443BasePrime15583 | exact w443BasePrime19112713
  · decide +kernel
theorem w443PrimeP : w443P.Prime := w443BasePrime2978334066791
theorem w443PrimeQ : w443Q.Prime :=
  prime_power_pocklington_fast w443P 267 w443Q 2 w443PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w443Window : intervalExcluded (w443N+1) w443U :=
  prime_power_adjacent_window w443P 266 w443Q w443N w443U 5 2
    w443PrimeP w443PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w443Complete : intervalExcluded 2 w443U :=
  intervalExcluded_join _ _ _ _ w442Complete w443Window (by decide +kernel)
theorem gap_at_least_three_w443 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w443U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w443Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w443PrimeQ
#print axioms w443Window
#print axioms gap_at_least_three_w443
end Erdos287
