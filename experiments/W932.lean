module
public import W931
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w932P : Nat := 6543101
def w932H : Nat := w932P^502
def w932N : Nat := 6*w932H
def w932Q : Nat := w932N+1
def w932U : Nat := 13590*(w932N/5000)
private theorem w932BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w932BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w932BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w932BasePrime1109 : Nat.Prime 1109 := by norm_num
private theorem w932BasePrime6543101 : Nat.Prime 6543101 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(59,1),(1109,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w932BasePrime2 | exact w932BasePrime5 | exact w932BasePrime59 | exact w932BasePrime1109
  · decide +kernel
theorem w932PrimeP : w932P.Prime := w932BasePrime6543101
theorem w932PrimeQ : w932Q.Prime :=
  prime_power_pocklington_fast w932P 502 w932Q 2 w932PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w932Window : intervalExcluded (w932N+1) w932U :=
  prime_power_adjacent_window w932P 501 w932Q w932N w932U 16 2
    w932PrimeP w932PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w932Complete : intervalExcluded 2 w932U :=
  intervalExcluded_join _ _ _ _ w931Complete w932Window (by decide +kernel)
theorem gap_at_least_three_w932 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w932U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w932Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w932PrimeQ
#print axioms w932Window
#print axioms gap_at_least_three_w932
end Erdos287
