module
public import W298
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w299P : Nat := 474563599607
def w299H : Nat := w299P^283
def w299N : Nat := 2*w299H
def w299Q : Nat := w299N+1
def w299U : Nat := 13590*(w299N/5000)
private theorem w299BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w299BasePrime904513 : Nat.Prime 904513 := by norm_num
private theorem w299BasePrime262331 : Nat.Prime 262331 := by norm_num
private theorem w299BasePrime474563599607 : Nat.Prime 474563599607 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(904513,1),(262331,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w299BasePrime2 | exact w299BasePrime904513 | exact w299BasePrime262331
  · decide +kernel
theorem w299PrimeP : w299P.Prime := w299BasePrime474563599607
theorem w299PrimeQ : w299Q.Prime :=
  prime_power_pocklington_fast w299P 283 w299Q 2 w299PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w299Window : intervalExcluded (w299N+1) w299U :=
  prime_power_adjacent_window w299P 282 w299Q w299N w299U 5 2
    w299PrimeP w299PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w299Complete : intervalExcluded 2 w299U :=
  intervalExcluded_join _ _ _ _ w298Complete w299Window (by decide +kernel)
theorem gap_at_least_three_w299 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w299U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w299Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w299PrimeQ
#print axioms w299Window
#print axioms gap_at_least_three_w299
end Erdos287
