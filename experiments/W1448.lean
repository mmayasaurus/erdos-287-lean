module
public import W1447
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1448P : Nat := 1773181867231
def w1448H : Nat := w1448P^287
def w1448N : Nat := 10*w1448H
def w1448Q : Nat := w1448N+1
def w1448U : Nat := 13590*(w1448N/5000)
private theorem w1448BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1448BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1448BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1448BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1448BasePrime557 : Nat.Prime 557 := by norm_num
private theorem w1448BasePrime274199 : Nat.Prime 274199 := by norm_num
private theorem w1448BasePrime1773181867231 : Nat.Prime 1773181867231 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(5,1),(43,1),(557,1),(274199,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1448BasePrime2 | exact w1448BasePrime3 | exact w1448BasePrime5 | exact w1448BasePrime43 | exact w1448BasePrime557 | exact w1448BasePrime274199
  · decide +kernel
theorem w1448PrimeP : w1448P.Prime := w1448BasePrime1773181867231
theorem w1448PrimeQ : w1448Q.Prime :=
  prime_power_pocklington_fast w1448P 287 w1448Q 2 w1448PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1448Window : intervalExcluded (w1448N+1) w1448U :=
  prime_power_adjacent_window w1448P 286 w1448Q w1448N w1448U 27 2
    w1448PrimeP w1448PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1448Complete : intervalExcluded 2 w1448U :=
  intervalExcluded_join _ _ _ _ w1447Complete w1448Window (by decide +kernel)
theorem gap_at_least_three_w1448 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1448U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1448Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1448PrimeQ
#print axioms w1448Window
#print axioms gap_at_least_three_w1448
end Erdos287
