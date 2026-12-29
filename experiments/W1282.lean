module
public import W1281
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1282P : Nat := 2558582870243
def w1282H : Nat := w1282P^281
def w1282N : Nat := 2*w1282H
def w1282Q : Nat := w1282N+1
def w1282U : Nat := 13590*(w1282N/5000)
private theorem w1282BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1282BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1282BasePrime353 : Nat.Prime 353 := by norm_num
private theorem w1282BasePrime2027 : Nat.Prime 2027 := by norm_num
private theorem w1282BasePrime255413 : Nat.Prime 255413 := by norm_num
private theorem w1282BasePrime2558582870243 : Nat.Prime 2558582870243 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(353,1),(2027,1),(255413,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1282BasePrime2 | exact w1282BasePrime7 | exact w1282BasePrime353 | exact w1282BasePrime2027 | exact w1282BasePrime255413
  · decide +kernel
theorem w1282PrimeP : w1282P.Prime := w1282BasePrime2558582870243
theorem w1282PrimeQ : w1282Q.Prime :=
  prime_power_pocklington_fast w1282P 281 w1282Q 2 w1282PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1282Window : intervalExcluded (w1282N+1) w1282U :=
  prime_power_adjacent_window w1282P 280 w1282Q w1282N w1282U 5 2
    w1282PrimeP w1282PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1282Complete : intervalExcluded 2 w1282U :=
  intervalExcluded_join _ _ _ _ w1281Complete w1282Window (by decide +kernel)
theorem gap_at_least_three_w1282 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1282U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1282Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1282PrimeQ
#print axioms w1282Window
#print axioms gap_at_least_three_w1282
end Erdos287
