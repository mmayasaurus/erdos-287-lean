module
public import W447
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w448P : Nat := 1599102385061
def w448H : Nat := w448P^273
def w448N : Nat := 6*w448H
def w448Q : Nat := w448N+1
def w448U : Nat := 13590*(w448N/5000)
private theorem w448BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w448BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w448BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w448BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w448BasePrime1327 : Nat.Prime 1327 := by norm_num
private theorem w448BasePrime95791 : Nat.Prime 95791 := by norm_num
private theorem w448BasePrime1599102385061 : Nat.Prime 1599102385061 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(17,1),(37,1),(1327,1),(95791,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w448BasePrime2 | exact w448BasePrime5 | exact w448BasePrime17 | exact w448BasePrime37 | exact w448BasePrime1327 | exact w448BasePrime95791
  · decide +kernel
theorem w448PrimeP : w448P.Prime := w448BasePrime1599102385061
theorem w448PrimeQ : w448Q.Prime :=
  prime_power_pocklington_fast w448P 273 w448Q 2 w448PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w448Window : intervalExcluded (w448N+1) w448U :=
  prime_power_adjacent_window w448P 272 w448Q w448N w448U 16 2
    w448PrimeP w448PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w448Complete : intervalExcluded 2 w448U :=
  intervalExcluded_join _ _ _ _ w447Complete w448Window (by decide +kernel)
theorem gap_at_least_three_w448 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w448U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w448Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w448PrimeQ
#print axioms w448Window
#print axioms gap_at_least_three_w448
end Erdos287
