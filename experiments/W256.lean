module
public import W255
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w256P : Nat := 870040063657
def w256H : Nat := w256P^276
def w256N : Nat := 10*w256H
def w256Q : Nat := w256N+1
def w256U : Nat := 13590*(w256N/5000)
private theorem w256BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w256BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w256BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w256BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w256BasePrime27241 : Nat.Prime 27241 := by norm_num
private theorem w256BasePrime119642473 : Nat.Prime 119642473 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(61,1),(27241,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w256BasePrime2 | exact w256BasePrime3 | exact w256BasePrime61 | exact w256BasePrime27241
  · decide +kernel
private theorem w256BasePrime870040063657 : Nat.Prime 870040063657 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,2),(101,1),(119642473,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w256BasePrime2 | exact w256BasePrime3 | exact w256BasePrime101 | exact w256BasePrime119642473
  · decide +kernel
theorem w256PrimeP : w256P.Prime := w256BasePrime870040063657
theorem w256PrimeQ : w256Q.Prime :=
  prime_power_pocklington_fast w256P 276 w256Q 2 w256PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w256Window : intervalExcluded (w256N+1) w256U :=
  prime_power_adjacent_window w256P 275 w256Q w256N w256U 27 2
    w256PrimeP w256PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w256Complete : intervalExcluded 2 w256U :=
  intervalExcluded_join _ _ _ _ w255Complete w256Window (by decide +kernel)
theorem gap_at_least_three_w256 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w256U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w256Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w256PrimeQ
#print axioms w256Window
#print axioms gap_at_least_three_w256
end Erdos287
