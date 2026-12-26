module
public import W840
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w841P : Nat := 37011625787
def w841H : Nat := w841P^322
def w841N : Nat := 4*w841H
def w841Q : Nat := w841N+1
def w841U : Nat := 13590*(w841N/5000)
private theorem w841BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w841BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w841BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w841BasePrime569 : Nat.Prime 569 := by norm_num
private theorem w841BasePrime36097 : Nat.Prime 36097 := by norm_num
private theorem w841BasePrime37011625787 : Nat.Prime 37011625787 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(53,1),(569,1),(36097,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w841BasePrime2 | exact w841BasePrime17 | exact w841BasePrime53 | exact w841BasePrime569 | exact w841BasePrime36097
  · decide +kernel
theorem w841PrimeP : w841P.Prime := w841BasePrime37011625787
theorem w841PrimeQ : w841Q.Prime :=
  prime_power_pocklington_fast w841P 322 w841Q 2 w841PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w841Window : intervalExcluded (w841N+1) w841U :=
  prime_power_adjacent_window w841P 321 w841Q w841N w841U 10 2
    w841PrimeP w841PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w841Complete : intervalExcluded 2 w841U :=
  intervalExcluded_join _ _ _ _ w840Complete w841Window (by decide +kernel)
theorem gap_at_least_three_w841 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w841U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w841Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w841PrimeQ
#print axioms w841Window
#print axioms gap_at_least_three_w841
end Erdos287
