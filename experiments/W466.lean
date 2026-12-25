module
public import W465
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w466P : Nat := 10298602207
def w466H : Nat := w466P^333
def w466N : Nat := 4*w466H
def w466Q : Nat := w466N+1
def w466U : Nat := 13590*(w466N/5000)
private theorem w466BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w466BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w466BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w466BasePrime1601 : Nat.Prime 1601 := by norm_num
private theorem w466BasePrime12323 : Nat.Prime 12323 := by norm_num
private theorem w466BasePrime10298602207 : Nat.Prime 10298602207 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(29,1),(1601,1),(12323,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w466BasePrime2 | exact w466BasePrime3 | exact w466BasePrime29 | exact w466BasePrime1601 | exact w466BasePrime12323
  · decide +kernel
theorem w466PrimeP : w466P.Prime := w466BasePrime10298602207
theorem w466PrimeQ : w466Q.Prime :=
  prime_power_pocklington_fast w466P 333 w466Q 2 w466PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w466Window : intervalExcluded (w466N+1) w466U :=
  prime_power_adjacent_window w466P 332 w466Q w466N w466U 10 2
    w466PrimeP w466PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w466Complete : intervalExcluded 2 w466U :=
  intervalExcluded_join _ _ _ _ w465Complete w466Window (by decide +kernel)
theorem gap_at_least_three_w466 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w466U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w466Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w466PrimeQ
#print axioms w466Window
#print axioms gap_at_least_three_w466
end Erdos287
