module
public import W1446
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1447P : Nat := 86393521
def w1447H : Nat := w1447P^443
def w1447N : Nat := 2*w1447H
def w1447Q : Nat := w1447N-1
def w1447U : Nat := 13590*(w1447Q/5000)
private theorem w1447BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1447BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1447BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1447BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1447BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1447BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1447BasePrime86393521 : Nat.Prime 86393521 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,4),(3,3),(5,1),(23,1),(37,1),(47,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1447BasePrime2 | exact w1447BasePrime3 | exact w1447BasePrime5 | exact w1447BasePrime23 | exact w1447BasePrime37 | exact w1447BasePrime47
  · decide +kernel
theorem w1447PrimeP : w1447P.Prime := w1447BasePrime86393521
theorem w1447PrimeQ : w1447Q.Prime :=
  companion_pair_pocklington w1447P 443 w1447Q w1447N 5 11682 w1447PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1447Window : intervalExcluded (w1447Q+1) w1447U :=
  prime_power_adjacent_window_both w1447Q 0 w1447P 442 w1447Q w1447U 2 5
    w1447PrimeQ w1447PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1447Complete : intervalExcluded 2 w1447U :=
  intervalExcluded_join _ _ _ _ w1446Complete w1447Window (by decide +kernel)
theorem gap_at_least_three_w1447 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1447U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1447Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1447PrimeQ
#print axioms w1447Window
#print axioms gap_at_least_three_w1447
end Erdos287
