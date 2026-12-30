module
public import W1315
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1316P : Nat := 20924429
def w1316H : Nat := w1316P^477
def w1316N : Nat := 2*w1316H
def w1316Q : Nat := w1316N+1
def w1316U : Nat := 13590*(w1316N/5000)
private theorem w1316BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1316BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1316BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1316BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1316BasePrime353 : Nat.Prime 353 := by norm_num
private theorem w1316BasePrime20924429 : Nat.Prime 20924429 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(29,1),(73,1),(353,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1316BasePrime2 | exact w1316BasePrime7 | exact w1316BasePrime29 | exact w1316BasePrime73 | exact w1316BasePrime353
  · decide +kernel
theorem w1316PrimeP : w1316P.Prime := w1316BasePrime20924429
theorem w1316PrimeQ : w1316Q.Prime :=
  prime_power_pocklington_fast w1316P 477 w1316Q 2 w1316PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1316Window : intervalExcluded (w1316N+1) w1316U :=
  prime_power_adjacent_window w1316P 476 w1316Q w1316N w1316U 5 2
    w1316PrimeP w1316PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1316Complete : intervalExcluded 2 w1316U :=
  intervalExcluded_join _ _ _ _ w1315Complete w1316Window (by decide +kernel)
theorem gap_at_least_three_w1316 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1316U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1316Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1316PrimeQ
#print axioms w1316Window
#print axioms gap_at_least_three_w1316
end Erdos287
