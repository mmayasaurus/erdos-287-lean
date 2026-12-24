module
public import W312
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w313P : Nat := 203104849
def w313H : Nat := w313P^398
def w313N : Nat := 6*w313H
def w313Q : Nat := w313N+1
def w313U : Nat := 13590*(w313N/5000)
private theorem w313BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w313BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w313BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w313BasePrime248903 : Nat.Prime 248903 := by norm_num
private theorem w313BasePrime203104849 : Nat.Prime 203104849 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=21) (factorization:=[(2,4),(3,1),(17,1),(248903,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w313BasePrime2 | exact w313BasePrime3 | exact w313BasePrime17 | exact w313BasePrime248903
  · decide +kernel
theorem w313PrimeP : w313P.Prime := w313BasePrime203104849
theorem w313PrimeQ : w313Q.Prime :=
  prime_power_pocklington_fast w313P 398 w313Q 2 w313PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w313Window : intervalExcluded (w313N+1) w313U :=
  prime_power_adjacent_window w313P 397 w313Q w313N w313U 16 2
    w313PrimeP w313PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w313Complete : intervalExcluded 2 w313U :=
  intervalExcluded_join _ _ _ _ w312Complete w313Window (by decide +kernel)
theorem gap_at_least_three_w313 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w313U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w313Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w313PrimeQ
#print axioms w313Window
#print axioms gap_at_least_three_w313
end Erdos287
