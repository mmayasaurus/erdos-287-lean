module
public import W1174
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1175P : Nat := 17057268673
def w1175H : Nat := w1175P^339
def w1175N : Nat := 4*w1175H
def w1175Q : Nat := w1175N+1
def w1175U : Nat := 13590*(w1175N/5000)
private theorem w1175BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1175BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1175BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1175BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1175BasePrime269 : Nat.Prime 269 := by norm_num
private theorem w1175BasePrime337 : Nat.Prime 337 := by norm_num
private theorem w1175BasePrime88839941 : Nat.Prime 88839941 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(7,2),(269,1),(337,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1175BasePrime2 | exact w1175BasePrime5 | exact w1175BasePrime7 | exact w1175BasePrime269 | exact w1175BasePrime337
  · decide +kernel
private theorem w1175BasePrime17057268673 : Nat.Prime 17057268673 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,6),(3,1),(88839941,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1175BasePrime2 | exact w1175BasePrime3 | exact w1175BasePrime88839941
  · decide +kernel
theorem w1175PrimeP : w1175P.Prime := w1175BasePrime17057268673
theorem w1175PrimeQ : w1175Q.Prime :=
  prime_power_pocklington_fast w1175P 339 w1175Q 2 w1175PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1175Window : intervalExcluded (w1175N+1) w1175U :=
  prime_power_adjacent_window w1175P 338 w1175Q w1175N w1175U 10 2
    w1175PrimeP w1175PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1175Complete : intervalExcluded 2 w1175U :=
  intervalExcluded_join _ _ _ _ w1174Complete w1175Window (by decide +kernel)
theorem gap_at_least_three_w1175 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1175U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1175Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1175PrimeQ
#print axioms w1175Window
#print axioms gap_at_least_three_w1175
end Erdos287
