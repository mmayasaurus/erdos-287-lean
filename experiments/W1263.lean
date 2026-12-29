module
public import W1262
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1263P : Nat := 6902291003
def w1263H : Nat := w1263P^354
def w1263N : Nat := 4*w1263H
def w1263Q : Nat := w1263N+1
def w1263U : Nat := 13590*(w1263N/5000)
private theorem w1263BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1263BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1263BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1263BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w1263BasePrime1289 : Nat.Prime 1289 := by norm_num
private theorem w1263BasePrime33506267 : Nat.Prime 33506267 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(41,1),(317,1),(1289,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1263BasePrime2 | exact w1263BasePrime41 | exact w1263BasePrime317 | exact w1263BasePrime1289
  · decide +kernel
private theorem w1263BasePrime6902291003 : Nat.Prime 6902291003 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(103,1),(33506267,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1263BasePrime2 | exact w1263BasePrime103 | exact w1263BasePrime33506267
  · decide +kernel
theorem w1263PrimeP : w1263P.Prime := w1263BasePrime6902291003
theorem w1263PrimeQ : w1263Q.Prime :=
  prime_power_pocklington_fast w1263P 354 w1263Q 2 w1263PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1263Window : intervalExcluded (w1263N+1) w1263U :=
  prime_power_adjacent_window w1263P 353 w1263Q w1263N w1263U 10 2
    w1263PrimeP w1263PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1263Complete : intervalExcluded 2 w1263U :=
  intervalExcluded_join _ _ _ _ w1262Complete w1263Window (by decide +kernel)
theorem gap_at_least_three_w1263 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1263U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1263Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1263PrimeQ
#print axioms w1263Window
#print axioms gap_at_least_three_w1263
end Erdos287
