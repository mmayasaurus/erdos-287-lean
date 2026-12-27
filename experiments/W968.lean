module
public import W967
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w968P : Nat := 549389361461
def w968H : Nat := w968P^292
def w968N : Nat := 10*w968H
def w968Q : Nat := w968N+1
def w968U : Nat := 13590*(w968N/5000)
private theorem w968BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w968BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w968BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w968BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w968BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w968BasePrime346207 : Nat.Prime 346207 := by norm_num
private theorem w968BasePrime1384829 : Nat.Prime 1384829 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(346207,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w968BasePrime2 | exact w968BasePrime346207
  · decide +kernel
private theorem w968BasePrime947223037 : Nat.Prime 947223037 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(19,1),(1384829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w968BasePrime2 | exact w968BasePrime3 | exact w968BasePrime19 | exact w968BasePrime1384829
  · decide +kernel
private theorem w968BasePrime549389361461 : Nat.Prime 549389361461 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(5,1),(29,1),(947223037,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w968BasePrime2 | exact w968BasePrime5 | exact w968BasePrime29 | exact w968BasePrime947223037
  · decide +kernel
theorem w968PrimeP : w968P.Prime := w968BasePrime549389361461
theorem w968PrimeQ : w968Q.Prime :=
  prime_power_pocklington_fast w968P 292 w968Q 2 w968PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w968Window : intervalExcluded (w968N+1) w968U :=
  prime_power_adjacent_window w968P 291 w968Q w968N w968U 27 2
    w968PrimeP w968PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w968Complete : intervalExcluded 2 w968U :=
  intervalExcluded_join _ _ _ _ w967Complete w968Window (by decide +kernel)
theorem gap_at_least_three_w968 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w968U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w968Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w968PrimeQ
#print axioms w968Window
#print axioms gap_at_least_three_w968
end Erdos287
