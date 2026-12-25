module
public import W433
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w434P : Nat := 3923548151
def w434H : Nat := w434P^347
def w434N : Nat := 8*w434H
def w434Q : Nat := w434N+1
def w434U : Nat := 13590*(w434N/5000)
private theorem w434BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w434BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w434BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w434BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w434BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w434BasePrime2069 : Nat.Prime 2069 := by norm_num
private theorem w434BasePrime3923548151 : Nat.Prime 3923548151 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,1),(5,2),(17,1),(23,1),(97,1),(2069,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w434BasePrime2 | exact w434BasePrime5 | exact w434BasePrime17 | exact w434BasePrime23 | exact w434BasePrime97 | exact w434BasePrime2069
  · decide +kernel
theorem w434PrimeP : w434P.Prime := w434BasePrime3923548151
theorem w434PrimeQ : w434Q.Prime :=
  prime_power_pocklington_fast w434P 347 w434Q 2 w434PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w434Window : intervalExcluded (w434N+1) w434U :=
  prime_power_adjacent_window w434P 346 w434Q w434N w434U 21 2
    w434PrimeP w434PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w434Complete : intervalExcluded 2 w434U :=
  intervalExcluded_join _ _ _ _ w433Complete w434Window (by decide +kernel)
theorem gap_at_least_three_w434 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w434U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w434Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w434PrimeQ
#print axioms w434Window
#print axioms gap_at_least_three_w434
end Erdos287
