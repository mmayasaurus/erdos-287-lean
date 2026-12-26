module
public import W849
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w850P : Nat := 694182253
def w850H : Nat := w850P^385
def w850N : Nat := 6*w850H
def w850Q : Nat := w850N+1
def w850U : Nat := 13590*(w850N/5000)
private theorem w850BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w850BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w850BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w850BasePrime503 : Nat.Prime 503 := by norm_num
private theorem w850BasePrime6053 : Nat.Prime 6053 := by norm_num
private theorem w850BasePrime694182253 : Nat.Prime 694182253 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(19,1),(503,1),(6053,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w850BasePrime2 | exact w850BasePrime3 | exact w850BasePrime19 | exact w850BasePrime503 | exact w850BasePrime6053
  · decide +kernel
theorem w850PrimeP : w850P.Prime := w850BasePrime694182253
theorem w850PrimeQ : w850Q.Prime :=
  prime_power_pocklington_fast w850P 385 w850Q 2 w850PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w850Window : intervalExcluded (w850N+1) w850U :=
  prime_power_adjacent_window w850P 384 w850Q w850N w850U 16 2
    w850PrimeP w850PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w850Complete : intervalExcluded 2 w850U :=
  intervalExcluded_join _ _ _ _ w849Complete w850Window (by decide +kernel)
theorem gap_at_least_three_w850 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w850U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w850Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w850PrimeQ
#print axioms w850Window
#print axioms gap_at_least_three_w850
end Erdos287
