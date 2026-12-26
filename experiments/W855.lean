module
public import W854
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w855P : Nat := 9932616098827
def w855H : Nat := w855P^262
def w855N : Nat := 4*w855H
def w855Q : Nat := w855N+1
def w855U : Nat := 13590*(w855N/5000)
private theorem w855BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w855BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w855BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w855BasePrime99719 : Nat.Prime 99719 := by norm_num
private theorem w855BasePrime721783 : Nat.Prime 721783 := by norm_num
private theorem w855BasePrime9932616098827 : Nat.Prime 9932616098827 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(23,1),(99719,1),(721783,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w855BasePrime2 | exact w855BasePrime3 | exact w855BasePrime23 | exact w855BasePrime99719 | exact w855BasePrime721783
  · decide +kernel
theorem w855PrimeP : w855P.Prime := w855BasePrime9932616098827
theorem w855PrimeQ : w855Q.Prime :=
  prime_power_pocklington_fast w855P 262 w855Q 2 w855PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w855Window : intervalExcluded (w855N+1) w855U :=
  prime_power_adjacent_window w855P 261 w855Q w855N w855U 10 2
    w855PrimeP w855PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w855Complete : intervalExcluded 2 w855U :=
  intervalExcluded_join _ _ _ _ w854Complete w855Window (by decide +kernel)
theorem gap_at_least_three_w855 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w855U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w855Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w855PrimeQ
#print axioms w855Window
#print axioms gap_at_least_three_w855
end Erdos287
