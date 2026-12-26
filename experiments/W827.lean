module
public import W826
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w827P : Nat := 19854719
def w827H : Nat := w827P^466
def w827N : Nat := 6*w827H
def w827Q : Nat := w827N+1
def w827U : Nat := 13590*(w827N/5000)
private theorem w827BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w827BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w827BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w827BasePrime20639 : Nat.Prime 20639 := by norm_num
private theorem w827BasePrime19854719 : Nat.Prime 19854719 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(13,1),(37,1),(20639,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w827BasePrime2 | exact w827BasePrime13 | exact w827BasePrime37 | exact w827BasePrime20639
  · decide +kernel
theorem w827PrimeP : w827P.Prime := w827BasePrime19854719
theorem w827PrimeQ : w827Q.Prime :=
  prime_power_pocklington_fast w827P 466 w827Q 2 w827PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w827Window : intervalExcluded (w827N+1) w827U :=
  prime_power_adjacent_window w827P 465 w827Q w827N w827U 16 2
    w827PrimeP w827PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w827Complete : intervalExcluded 2 w827U :=
  intervalExcluded_join _ _ _ _ w826Complete w827Window (by decide +kernel)
theorem gap_at_least_three_w827 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w827U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w827Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w827PrimeQ
#print axioms w827Window
#print axioms gap_at_least_three_w827
end Erdos287
