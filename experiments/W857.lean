module
public import W856
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w857P : Nat := 420488615171
def w857H : Nat := w857P^293
def w857N : Nat := 2*w857H
def w857Q : Nat := w857N+1
def w857U : Nat := 13590*(w857N/5000)
private theorem w857BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w857BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w857BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w857BasePrime46049 : Nat.Prime 46049 := by norm_num
private theorem w857BasePrime70241 : Nat.Prime 70241 := by norm_num
private theorem w857BasePrime420488615171 : Nat.Prime 420488615171 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(13,1),(46049,1),(70241,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w857BasePrime2 | exact w857BasePrime5 | exact w857BasePrime13 | exact w857BasePrime46049 | exact w857BasePrime70241
  · decide +kernel
theorem w857PrimeP : w857P.Prime := w857BasePrime420488615171
theorem w857PrimeQ : w857Q.Prime :=
  prime_power_pocklington_fast w857P 293 w857Q 2 w857PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w857Window : intervalExcluded (w857N+1) w857U :=
  prime_power_adjacent_window w857P 292 w857Q w857N w857U 5 2
    w857PrimeP w857PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w857Complete : intervalExcluded 2 w857U :=
  intervalExcluded_join _ _ _ _ w856Complete w857Window (by decide +kernel)
theorem gap_at_least_three_w857 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w857U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w857Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w857PrimeQ
#print axioms w857Window
#print axioms gap_at_least_three_w857
end Erdos287
