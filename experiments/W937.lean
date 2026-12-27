module
public import W936
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w937P : Nat := 34529263
def w937H : Nat := w937P^454
def w937N : Nat := 4*w937H
def w937Q : Nat := w937N+1
def w937U : Nat := 13590*(w937N/5000)
private theorem w937BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w937BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w937BasePrime2381 : Nat.Prime 2381 := by norm_num
private theorem w937BasePrime2417 : Nat.Prime 2417 := by norm_num
private theorem w937BasePrime34529263 : Nat.Prime 34529263 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(2381,1),(2417,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w937BasePrime2 | exact w937BasePrime3 | exact w937BasePrime2381 | exact w937BasePrime2417
  · decide +kernel
theorem w937PrimeP : w937P.Prime := w937BasePrime34529263
theorem w937PrimeQ : w937Q.Prime :=
  prime_power_pocklington_fast w937P 454 w937Q 2 w937PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w937Window : intervalExcluded (w937N+1) w937U :=
  prime_power_adjacent_window w937P 453 w937Q w937N w937U 10 2
    w937PrimeP w937PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w937Complete : intervalExcluded 2 w937U :=
  intervalExcluded_join _ _ _ _ w936Complete w937Window (by decide +kernel)
theorem gap_at_least_three_w937 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w937U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w937Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w937PrimeQ
#print axioms w937Window
#print axioms gap_at_least_three_w937
end Erdos287
