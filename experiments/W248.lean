module
public import W247
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w248P : Nat := 12711469817
def w248H : Nat := w248P^326
def w248N : Nat := 4*w248H
def w248Q : Nat := w248N+1
def w248U : Nat := 13590*(w248N/5000)
private theorem w248BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w248BasePrime1439 : Nat.Prime 1439 := by norm_num
private theorem w248BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w248BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w248BasePrime1104193 : Nat.Prime 1104193 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,6),(3,5),(71,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w248BasePrime2 | exact w248BasePrime3 | exact w248BasePrime71
  · decide +kernel
private theorem w248BasePrime12711469817 : Nat.Prime 12711469817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(1439,1),(1104193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w248BasePrime2 | exact w248BasePrime1439 | exact w248BasePrime1104193
  · decide +kernel
theorem w248PrimeP : w248P.Prime := w248BasePrime12711469817
theorem w248PrimeQ : w248Q.Prime :=
  prime_power_pocklington_fast w248P 326 w248Q 2 w248PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w248Window : intervalExcluded (w248N+1) w248U :=
  prime_power_adjacent_window w248P 325 w248Q w248N w248U 10 2
    w248PrimeP w248PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w248Complete : intervalExcluded 2 w248U :=
  intervalExcluded_join _ _ _ _ w247Complete w248Window (by decide +kernel)
theorem gap_at_least_three_w248 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w248U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w248Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w248PrimeQ
#print axioms w248Window
#print axioms gap_at_least_three_w248
end Erdos287
