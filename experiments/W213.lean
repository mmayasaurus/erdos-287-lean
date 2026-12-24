module
public import W212
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w213P : Nat := 8516567
def w213H : Nat := w213P^474
def w213N : Nat := 4*w213H
def w213Q : Nat := w213N+1
def w213U : Nat := 13590*(w213N/5000)
private theorem w213BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w213BasePrime1217 : Nat.Prime 1217 := by norm_num
private theorem w213BasePrime3499 : Nat.Prime 3499 := by norm_num
private theorem w213BasePrime8516567 : Nat.Prime 8516567 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1217,1),(3499,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w213BasePrime2 | exact w213BasePrime1217 | exact w213BasePrime3499
  · decide +kernel
theorem w213PrimeP : w213P.Prime := w213BasePrime8516567
theorem w213PrimeQ : w213Q.Prime :=
  prime_power_pocklington_fast w213P 474 w213Q 2 w213PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w213Window : intervalExcluded (w213N+1) w213U :=
  prime_power_adjacent_window w213P 473 w213Q w213N w213U 10 2
    w213PrimeP w213PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w213Complete : intervalExcluded 2 w213U :=
  intervalExcluded_join _ _ _ _ w212Complete w213Window (by decide +kernel)
theorem gap_at_least_three_w213 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w213U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w213Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w213PrimeQ
#print axioms w213Window
#print axioms gap_at_least_three_w213
end Erdos287
