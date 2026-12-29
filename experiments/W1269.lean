module
public import W1268
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1269P : Nat := 188975330081
def w1269H : Nat := w1269P^309
def w1269N : Nat := 2*w1269H
def w1269Q : Nat := w1269N+1
def w1269U : Nat := 13590*(w1269N/5000)
private theorem w1269BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1269BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1269BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1269BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1269BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1269BasePrime6373 : Nat.Prime 6373 := by norm_num
private theorem w1269BasePrime2523709 : Nat.Prime 2523709 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,2),(11,1),(6373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1269BasePrime2 | exact w1269BasePrime3 | exact w1269BasePrime11 | exact w1269BasePrime6373
  · decide +kernel
private theorem w1269BasePrime1181095813 : Nat.Prime 1181095813 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,2),(13,1),(2523709,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1269BasePrime2 | exact w1269BasePrime3 | exact w1269BasePrime13 | exact w1269BasePrime2523709
  · decide +kernel
private theorem w1269BasePrime188975330081 : Nat.Prime 188975330081 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(5,1),(1181095813,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1269BasePrime2 | exact w1269BasePrime5 | exact w1269BasePrime1181095813
  · decide +kernel
theorem w1269PrimeP : w1269P.Prime := w1269BasePrime188975330081
theorem w1269PrimeQ : w1269Q.Prime :=
  prime_power_pocklington_fast w1269P 309 w1269Q 2 w1269PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1269Window : intervalExcluded (w1269N+1) w1269U :=
  prime_power_adjacent_window w1269P 308 w1269Q w1269N w1269U 5 2
    w1269PrimeP w1269PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1269Complete : intervalExcluded 2 w1269U :=
  intervalExcluded_join _ _ _ _ w1268Complete w1269Window (by decide +kernel)
theorem gap_at_least_three_w1269 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1269U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1269Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1269PrimeQ
#print axioms w1269Window
#print axioms gap_at_least_three_w1269
end Erdos287
