module
public import W1098
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1099P : Nat := 737946150847
def w1099H : Nat := w1099P^291
def w1099N : Nat := 4*w1099H
def w1099Q : Nat := w1099N+1
def w1099U : Nat := 13590*(w1099N/5000)
private theorem w1099BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1099BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1099BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1099BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w1099BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w1099BasePrime92623 : Nat.Prime 92623 := by norm_num
private theorem w1099BasePrime737946150847 : Nat.Prime 737946150847 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(41,1),(139,1),(233,1),(92623,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1099BasePrime2 | exact w1099BasePrime3 | exact w1099BasePrime41 | exact w1099BasePrime139 | exact w1099BasePrime233 | exact w1099BasePrime92623
  · decide +kernel
theorem w1099PrimeP : w1099P.Prime := w1099BasePrime737946150847
theorem w1099PrimeQ : w1099Q.Prime :=
  prime_power_pocklington_fast w1099P 291 w1099Q 2 w1099PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1099Window : intervalExcluded (w1099N+1) w1099U :=
  prime_power_adjacent_window w1099P 290 w1099Q w1099N w1099U 10 2
    w1099PrimeP w1099PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1099Complete : intervalExcluded 2 w1099U :=
  intervalExcluded_join _ _ _ _ w1098Complete w1099Window (by decide +kernel)
theorem gap_at_least_three_w1099 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1099U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1099Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1099PrimeQ
#print axioms w1099Window
#print axioms gap_at_least_three_w1099
end Erdos287
