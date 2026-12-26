module
public import W855
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w856P : Nat := 18057902441
def w856H : Nat := w856P^332
def w856N : Nat := 6*w856H
def w856Q : Nat := w856N+1
def w856U : Nat := 13590*(w856N/5000)
private theorem w856BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w856BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w856BasePrime37013 : Nat.Prime 37013 := by norm_num
private theorem w856BasePrime12197 : Nat.Prime 12197 := by norm_num
private theorem w856BasePrime18057902441 : Nat.Prime 18057902441 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(37013,1),(12197,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w856BasePrime2 | exact w856BasePrime5 | exact w856BasePrime37013 | exact w856BasePrime12197
  · decide +kernel
theorem w856PrimeP : w856P.Prime := w856BasePrime18057902441
theorem w856PrimeQ : w856Q.Prime :=
  prime_power_pocklington_fast w856P 332 w856Q 2 w856PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w856Window : intervalExcluded (w856N+1) w856U :=
  prime_power_adjacent_window w856P 331 w856Q w856N w856U 16 2
    w856PrimeP w856PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w856Complete : intervalExcluded 2 w856U :=
  intervalExcluded_join _ _ _ _ w855Complete w856Window (by decide +kernel)
theorem gap_at_least_three_w856 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w856U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w856Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w856PrimeQ
#print axioms w856Window
#print axioms gap_at_least_three_w856
end Erdos287
