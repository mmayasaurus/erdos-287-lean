module
public import W662
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w663P : Nat := 10085047009
def w663H : Nat := w663P^337
def w663N : Nat := 4*w663H
def w663Q : Nat := w663N+1
def w663U : Nat := 13590*(w663N/5000)
private theorem w663BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w663BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w663BasePrime2309 : Nat.Prime 2309 := by norm_num
private theorem w663BasePrime45497 : Nat.Prime 45497 := by norm_num
private theorem w663BasePrime10085047009 : Nat.Prime 10085047009 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,5),(3,1),(2309,1),(45497,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w663BasePrime2 | exact w663BasePrime3 | exact w663BasePrime2309 | exact w663BasePrime45497
  · decide +kernel
theorem w663PrimeP : w663P.Prime := w663BasePrime10085047009
theorem w663PrimeQ : w663Q.Prime :=
  prime_power_pocklington_fast w663P 337 w663Q 2 w663PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w663Window : intervalExcluded (w663N+1) w663U :=
  prime_power_adjacent_window w663P 336 w663Q w663N w663U 10 2
    w663PrimeP w663PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w663Complete : intervalExcluded 2 w663U :=
  intervalExcluded_join _ _ _ _ w662Complete w663Window (by decide +kernel)
theorem gap_at_least_three_w663 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w663U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w663Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w663PrimeQ
#print axioms w663Window
#print axioms gap_at_least_three_w663
end Erdos287
