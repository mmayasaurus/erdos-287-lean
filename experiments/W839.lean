module
public import W838
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w839P : Nat := 56312401
def w839H : Nat := w839P^439
def w839N : Nat := 6*w839H
def w839Q : Nat := w839N+1
def w839U : Nat := 13590*(w839N/5000)
private theorem w839BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w839BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w839BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w839BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w839BasePrime281 : Nat.Prime 281 := by norm_num
private theorem w839BasePrime56312401 : Nat.Prime 56312401 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,1),(5,2),(167,1),(281,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w839BasePrime2 | exact w839BasePrime3 | exact w839BasePrime5 | exact w839BasePrime167 | exact w839BasePrime281
  · decide +kernel
theorem w839PrimeP : w839P.Prime := w839BasePrime56312401
theorem w839PrimeQ : w839Q.Prime :=
  prime_power_pocklington_fast w839P 439 w839Q 2 w839PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w839Window : intervalExcluded (w839N+1) w839U :=
  prime_power_adjacent_window w839P 438 w839Q w839N w839U 16 2
    w839PrimeP w839PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w839Complete : intervalExcluded 2 w839U :=
  intervalExcluded_join _ _ _ _ w838Complete w839Window (by decide +kernel)
theorem gap_at_least_three_w839 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w839U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w839Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w839PrimeQ
#print axioms w839Window
#print axioms gap_at_least_three_w839
end Erdos287
