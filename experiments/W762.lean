module
public import W761
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w762P : Nat := 2159101457
def w762H : Nat := w762P^363
def w762N : Nat := 2*w762H
def w762Q : Nat := w762N+1
def w762U : Nat := 13590*(w762N/5000)
private theorem w762BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w762BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w762BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w762BasePrime57107 : Nat.Prime 57107 := by norm_num
private theorem w762BasePrime2159101457 : Nat.Prime 2159101457 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(17,1),(139,1),(57107,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w762BasePrime2 | exact w762BasePrime17 | exact w762BasePrime139 | exact w762BasePrime57107
  · decide +kernel
theorem w762PrimeP : w762P.Prime := w762BasePrime2159101457
theorem w762PrimeQ : w762Q.Prime :=
  prime_power_pocklington_fast w762P 363 w762Q 2 w762PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w762Window : intervalExcluded (w762N+1) w762U :=
  prime_power_adjacent_window w762P 362 w762Q w762N w762U 5 2
    w762PrimeP w762PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w762Complete : intervalExcluded 2 w762U :=
  intervalExcluded_join _ _ _ _ w761Complete w762Window (by decide +kernel)
theorem gap_at_least_three_w762 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w762U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w762Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w762PrimeQ
#print axioms w762Window
#print axioms gap_at_least_three_w762
end Erdos287
