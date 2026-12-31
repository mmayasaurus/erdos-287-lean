module
public import W1439
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1440P : Nat := 120597761
def w1440H : Nat := w1440P^435
def w1440N : Nat := 2*w1440H
def w1440Q : Nat := w1440N+1
def w1440U : Nat := 13590*(w1440N/5000)
private theorem w1440BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1440BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1440BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1440BasePrime1327 : Nat.Prime 1327 := by norm_num
private theorem w1440BasePrime120597761 : Nat.Prime 120597761 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,8),(5,1),(71,1),(1327,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1440BasePrime2 | exact w1440BasePrime5 | exact w1440BasePrime71 | exact w1440BasePrime1327
  · decide +kernel
theorem w1440PrimeP : w1440P.Prime := w1440BasePrime120597761
theorem w1440PrimeQ : w1440Q.Prime :=
  prime_power_pocklington_fast w1440P 435 w1440Q 2 w1440PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1440Window : intervalExcluded (w1440N+1) w1440U :=
  prime_power_adjacent_window w1440P 434 w1440Q w1440N w1440U 5 2
    w1440PrimeP w1440PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1440Complete : intervalExcluded 2 w1440U :=
  intervalExcluded_join _ _ _ _ w1439Complete w1440Window (by decide +kernel)
theorem gap_at_least_three_w1440 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1440U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1440Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1440PrimeQ
#print axioms w1440Window
#print axioms gap_at_least_three_w1440
end Erdos287
