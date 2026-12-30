module
public import W1318
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1319P : Nat := 3772103
def w1319H : Nat := w1319P^531
def w1319N : Nat := 6*w1319H
def w1319Q : Nat := w1319N+1
def w1319U : Nat := 13590*(w1319N/5000)
private theorem w1319BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1319BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1319BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1319BasePrime563 : Nat.Prime 563 := by norm_num
private theorem w1319BasePrime1886051 : Nat.Prime 1886051 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,2),(67,1),(563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1319BasePrime2 | exact w1319BasePrime5 | exact w1319BasePrime67 | exact w1319BasePrime563
  · decide +kernel
private theorem w1319BasePrime3772103 : Nat.Prime 3772103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1886051,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1319BasePrime2 | exact w1319BasePrime1886051
  · decide +kernel
theorem w1319PrimeP : w1319P.Prime := w1319BasePrime3772103
theorem w1319PrimeQ : w1319Q.Prime :=
  prime_power_pocklington_fast w1319P 531 w1319Q 2 w1319PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1319Window : intervalExcluded (w1319N+1) w1319U :=
  prime_power_adjacent_window w1319P 530 w1319Q w1319N w1319U 16 2
    w1319PrimeP w1319PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1319Complete : intervalExcluded 2 w1319U :=
  intervalExcluded_join _ _ _ _ w1318Complete w1319Window (by decide +kernel)
theorem gap_at_least_three_w1319 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1319U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1319Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1319PrimeQ
#print axioms w1319Window
#print axioms gap_at_least_three_w1319
end Erdos287
