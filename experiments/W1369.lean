module
public import W1368
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1369P : Nat := 103055587343
def w1369H : Nat := w1369P^318
def w1369N : Nat := 4*w1369H
def w1369Q : Nat := w1369N+1
def w1369U : Nat := 13590*(w1369N/5000)
private theorem w1369BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1369BasePrime73453 : Nat.Prime 73453 := by norm_num
private theorem w1369BasePrime701507 : Nat.Prime 701507 := by norm_num
private theorem w1369BasePrime103055587343 : Nat.Prime 103055587343 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(73453,1),(701507,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1369BasePrime2 | exact w1369BasePrime73453 | exact w1369BasePrime701507
  · decide +kernel
theorem w1369PrimeP : w1369P.Prime := w1369BasePrime103055587343
theorem w1369PrimeQ : w1369Q.Prime :=
  prime_power_pocklington_fast w1369P 318 w1369Q 2 w1369PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1369Window : intervalExcluded (w1369N+1) w1369U :=
  prime_power_adjacent_window w1369P 317 w1369Q w1369N w1369U 10 2
    w1369PrimeP w1369PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1369Complete : intervalExcluded 2 w1369U :=
  intervalExcluded_join _ _ _ _ w1368Complete w1369Window (by decide +kernel)
theorem gap_at_least_three_w1369 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1369U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1369Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1369PrimeQ
#print axioms w1369Window
#print axioms gap_at_least_three_w1369
end Erdos287
