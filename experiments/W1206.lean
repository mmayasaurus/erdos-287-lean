module
public import W1205
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1206P : Nat := 3109501
def w1206H : Nat := w1206P^535
def w1206N : Nat := 6*w1206H
def w1206Q : Nat := w1206N+1
def w1206U : Nat := 13590*(w1206N/5000)
private theorem w1206BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1206BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1206BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1206BasePrime691 : Nat.Prime 691 := by norm_num
private theorem w1206BasePrime3109501 : Nat.Prime 3109501 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5,3),(691,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1206BasePrime2 | exact w1206BasePrime3 | exact w1206BasePrime5 | exact w1206BasePrime691
  · decide +kernel
theorem w1206PrimeP : w1206P.Prime := w1206BasePrime3109501
theorem w1206PrimeQ : w1206Q.Prime :=
  prime_power_pocklington_fast w1206P 535 w1206Q 2 w1206PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1206Window : intervalExcluded (w1206N+1) w1206U :=
  prime_power_adjacent_window w1206P 534 w1206Q w1206N w1206U 16 2
    w1206PrimeP w1206PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1206Complete : intervalExcluded 2 w1206U :=
  intervalExcluded_join _ _ _ _ w1205Complete w1206Window (by decide +kernel)
theorem gap_at_least_three_w1206 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1206U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1206Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1206PrimeQ
#print axioms w1206Window
#print axioms gap_at_least_three_w1206
end Erdos287
