module
public import W1125
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1126P : Nat := 1236337097011
def w1126H : Nat := w1126P^286
def w1126N : Nat := 6*w1126H
def w1126Q : Nat := w1126N+1
def w1126U : Nat := 13590*(w1126N/5000)
private theorem w1126BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1126BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1126BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1126BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1126BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1126BasePrime37013 : Nat.Prime 37013 := by norm_num
private theorem w1126BasePrime1421077123 : Nat.Prime 1421077123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,5),(79,1),(37013,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1126BasePrime2 | exact w1126BasePrime3 | exact w1126BasePrime79 | exact w1126BasePrime37013
  · decide +kernel
private theorem w1126BasePrime1236337097011 : Nat.Prime 1236337097011 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(29,1),(1421077123,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1126BasePrime2 | exact w1126BasePrime3 | exact w1126BasePrime5 | exact w1126BasePrime29 | exact w1126BasePrime1421077123
  · decide +kernel
theorem w1126PrimeP : w1126P.Prime := w1126BasePrime1236337097011
theorem w1126PrimeQ : w1126Q.Prime :=
  prime_power_pocklington_fast w1126P 286 w1126Q 2 w1126PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1126Window : intervalExcluded (w1126N+1) w1126U :=
  prime_power_adjacent_window w1126P 285 w1126Q w1126N w1126U 16 2
    w1126PrimeP w1126PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1126Complete : intervalExcluded 2 w1126U :=
  intervalExcluded_join _ _ _ _ w1125Complete w1126Window (by decide +kernel)
theorem gap_at_least_three_w1126 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1126U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1126Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1126PrimeQ
#print axioms w1126Window
#print axioms gap_at_least_three_w1126
end Erdos287
