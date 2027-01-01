module
public import W1573
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1574P : Nat := 136502273
def w1574H : Nat := w1574P^435
def w1574N : Nat := 6*w1574H
def w1574Q : Nat := w1574N+1
def w1574U : Nat := 13590*(w1574N/5000)
private theorem w1574BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1574BasePrime133303 : Nat.Prime 133303 := by norm_num
private theorem w1574BasePrime136502273 : Nat.Prime 136502273 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,10),(133303,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1574BasePrime2 | exact w1574BasePrime133303
  · decide +kernel
theorem w1574PrimeP : w1574P.Prime := w1574BasePrime136502273
theorem w1574PrimeQ : w1574Q.Prime :=
  prime_power_pocklington_fast w1574P 435 w1574Q 2 w1574PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1574Window : intervalExcluded (w1574N+1) w1574U :=
  prime_power_adjacent_window w1574P 434 w1574Q w1574N w1574U 16 2
    w1574PrimeP w1574PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1574Complete : intervalExcluded 2 w1574U :=
  intervalExcluded_join _ _ _ _ w1573Complete w1574Window (by decide +kernel)
theorem gap_at_least_three_w1574 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1574U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1574Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1574PrimeQ
#print axioms w1574Window
#print axioms gap_at_least_three_w1574
end Erdos287
