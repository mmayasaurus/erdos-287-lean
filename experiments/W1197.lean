module
public import W1196
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1197P : Nat := 28822528719097
def w1197H : Nat := w1197P^258
def w1197N : Nat := 4*w1197H
def w1197Q : Nat := w1197N+1
def w1197U : Nat := 13590*(w1197N/5000)
private theorem w1197BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1197BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1197BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1197BasePrime1301 : Nat.Prime 1301 := by norm_num
private theorem w1197BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1197BasePrime257 : Nat.Prime 257 := by norm_num
private theorem w1197BasePrime2069 : Nat.Prime 2069 := by norm_num
private theorem w1197BasePrime2126933 : Nat.Prime 2126933 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(257,1),(2069,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1197BasePrime2 | exact w1197BasePrime257 | exact w1197BasePrime2069
  · decide +kernel
private theorem w1197BasePrime131869847 : Nat.Prime 131869847 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(31,1),(2126933,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1197BasePrime2 | exact w1197BasePrime31 | exact w1197BasePrime2126933
  · decide +kernel
private theorem w1197BasePrime28822528719097 : Nat.Prime 28822528719097 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(7,1),(1301,1),(131869847,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1197BasePrime2 | exact w1197BasePrime3 | exact w1197BasePrime7 | exact w1197BasePrime1301 | exact w1197BasePrime131869847
  · decide +kernel
theorem w1197PrimeP : w1197P.Prime := w1197BasePrime28822528719097
theorem w1197PrimeQ : w1197Q.Prime :=
  prime_power_pocklington_fast w1197P 258 w1197Q 2 w1197PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1197Window : intervalExcluded (w1197N+1) w1197U :=
  prime_power_adjacent_window w1197P 257 w1197Q w1197N w1197U 10 2
    w1197PrimeP w1197PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1197Complete : intervalExcluded 2 w1197U :=
  intervalExcluded_join _ _ _ _ w1196Complete w1197Window (by decide +kernel)
theorem gap_at_least_three_w1197 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1197U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1197Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1197PrimeQ
#print axioms w1197Window
#print axioms gap_at_least_three_w1197
end Erdos287
