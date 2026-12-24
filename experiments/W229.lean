module
public import W228
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w229P : Nat := 12704453
def w229H : Nat := w229P^463
def w229N : Nat := 6*w229H
def w229Q : Nat := w229N+1
def w229U : Nat := 13590*(w229N/5000)
private theorem w229BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w229BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w229BasePrime66169 : Nat.Prime 66169 := by norm_num
private theorem w229BasePrime3176113 : Nat.Prime 3176113 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(66169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w229BasePrime2 | exact w229BasePrime3 | exact w229BasePrime66169
  · decide +kernel
private theorem w229BasePrime12704453 : Nat.Prime 12704453 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3176113,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w229BasePrime2 | exact w229BasePrime3176113
  · decide +kernel
theorem w229PrimeP : w229P.Prime := w229BasePrime12704453
theorem w229PrimeQ : w229Q.Prime :=
  prime_power_pocklington_fast w229P 463 w229Q 2 w229PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w229Window : intervalExcluded (w229N+1) w229U :=
  prime_power_adjacent_window w229P 462 w229Q w229N w229U 16 2
    w229PrimeP w229PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w229Complete : intervalExcluded 2 w229U :=
  intervalExcluded_join _ _ _ _ w228Complete w229Window (by decide +kernel)
theorem gap_at_least_three_w229 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w229U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w229Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w229PrimeQ
#print axioms w229Window
#print axioms gap_at_least_three_w229
end Erdos287
