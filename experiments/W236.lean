module
public import W235
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w236P : Nat := 274396453
def w236H : Nat := w236P^390
def w236N : Nat := 4*w236H
def w236Q : Nat := w236N+1
def w236U : Nat := 13590*(w236N/5000)
private theorem w236BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w236BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w236BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w236BasePrime853 : Nat.Prime 853 := by norm_num
private theorem w236BasePrime2437 : Nat.Prime 2437 := by norm_num
private theorem w236BasePrime274396453 : Nat.Prime 274396453 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(853,1),(2437,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w236BasePrime2 | exact w236BasePrime3 | exact w236BasePrime11 | exact w236BasePrime853 | exact w236BasePrime2437
  · decide +kernel
theorem w236PrimeP : w236P.Prime := w236BasePrime274396453
theorem w236PrimeQ : w236Q.Prime :=
  prime_power_pocklington_fast w236P 390 w236Q 2 w236PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w236Window : intervalExcluded (w236N+1) w236U :=
  prime_power_adjacent_window w236P 389 w236Q w236N w236U 10 2
    w236PrimeP w236PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w236Complete : intervalExcluded 2 w236U :=
  intervalExcluded_join _ _ _ _ w235Complete w236Window (by decide +kernel)
theorem gap_at_least_three_w236 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w236U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w236Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w236PrimeQ
#print axioms w236Window
#print axioms gap_at_least_three_w236
end Erdos287
