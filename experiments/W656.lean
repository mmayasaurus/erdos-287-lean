module
public import W655
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w656P : Nat := 18307411
def w656H : Nat := w656P^464
def w656N : Nat := 6*w656H
def w656Q : Nat := w656N+1
def w656U : Nat := 13590*(w656N/5000)
private theorem w656BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w656BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w656BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w656BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w656BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w656BasePrime1913 : Nat.Prime 1913 := by norm_num
private theorem w656BasePrime18307411 : Nat.Prime 18307411 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(11,1),(29,1),(1913,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w656BasePrime2 | exact w656BasePrime3 | exact w656BasePrime5 | exact w656BasePrime11 | exact w656BasePrime29 | exact w656BasePrime1913
  · decide +kernel
theorem w656PrimeP : w656P.Prime := w656BasePrime18307411
theorem w656PrimeQ : w656Q.Prime :=
  prime_power_pocklington_fast w656P 464 w656Q 2 w656PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w656Window : intervalExcluded (w656N+1) w656U :=
  prime_power_adjacent_window w656P 463 w656Q w656N w656U 16 2
    w656PrimeP w656PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w656Complete : intervalExcluded 2 w656U :=
  intervalExcluded_join _ _ _ _ w655Complete w656Window (by decide +kernel)
theorem gap_at_least_three_w656 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w656U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w656Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w656PrimeQ
#print axioms w656Window
#print axioms gap_at_least_three_w656
end Erdos287
