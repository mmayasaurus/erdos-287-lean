module
public import W776
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w777P : Nat := 7166799131
def w777H : Nat := w777P^344
def w777N : Nat := 6*w777H
def w777Q : Nat := w777N+1
def w777U : Nat := 13590*(w777N/5000)
private theorem w777BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w777BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w777BasePrime1373 : Nat.Prime 1373 := by norm_num
private theorem w777BasePrime521981 : Nat.Prime 521981 := by norm_num
private theorem w777BasePrime7166799131 : Nat.Prime 7166799131 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(1373,1),(521981,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w777BasePrime2 | exact w777BasePrime5 | exact w777BasePrime1373 | exact w777BasePrime521981
  · decide +kernel
theorem w777PrimeP : w777P.Prime := w777BasePrime7166799131
theorem w777PrimeQ : w777Q.Prime :=
  prime_power_pocklington_fast w777P 344 w777Q 2 w777PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w777Window : intervalExcluded (w777N+1) w777U :=
  prime_power_adjacent_window w777P 343 w777Q w777N w777U 16 2
    w777PrimeP w777PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w777Complete : intervalExcluded 2 w777U :=
  intervalExcluded_join _ _ _ _ w776Complete w777Window (by decide +kernel)
theorem gap_at_least_three_w777 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w777U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w777Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w777PrimeQ
#print axioms w777Window
#print axioms gap_at_least_three_w777
end Erdos287
