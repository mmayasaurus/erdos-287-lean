module
public import W365
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w366P : Nat := 1277540140813
def w366H : Nat := w366P^274
def w366N : Nat := 4*w366H
def w366Q : Nat := w366N+1
def w366U : Nat := 13590*(w366N/5000)
private theorem w366BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w366BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w366BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w366BasePrime3001 : Nat.Prime 3001 := by norm_num
private theorem w366BasePrime682219 : Nat.Prime 682219 := by norm_num
private theorem w366BasePrime2728877 : Nat.Prime 2728877 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(682219,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w366BasePrime2 | exact w366BasePrime682219
  · decide +kernel
private theorem w366BasePrime1277540140813 : Nat.Prime 1277540140813 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(13,1),(3001,1),(2728877,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w366BasePrime2 | exact w366BasePrime3 | exact w366BasePrime13 | exact w366BasePrime3001 | exact w366BasePrime2728877
  · decide +kernel
theorem w366PrimeP : w366P.Prime := w366BasePrime1277540140813
theorem w366PrimeQ : w366Q.Prime :=
  prime_power_pocklington_fast w366P 274 w366Q 2 w366PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w366Window : intervalExcluded (w366N+1) w366U :=
  prime_power_adjacent_window w366P 273 w366Q w366N w366U 10 2
    w366PrimeP w366PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w366Complete : intervalExcluded 2 w366U :=
  intervalExcluded_join _ _ _ _ w365Complete w366Window (by decide +kernel)
theorem gap_at_least_three_w366 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w366U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w366Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w366PrimeQ
#print axioms w366Window
#print axioms gap_at_least_three_w366
end Erdos287
