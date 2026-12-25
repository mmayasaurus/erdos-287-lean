module
public import W600
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w601P : Nat := 2423753
def w601H : Nat := w601P^526
def w601N : Nat := 4*w601H
def w601Q : Nat := w601N+1
def w601U : Nat := 13590*(w601N/5000)
private theorem w601BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w601BasePrime302969 : Nat.Prime 302969 := by norm_num
private theorem w601BasePrime2423753 : Nat.Prime 2423753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(302969,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w601BasePrime2 | exact w601BasePrime302969
  · decide +kernel
theorem w601PrimeP : w601P.Prime := w601BasePrime2423753
theorem w601PrimeQ : w601Q.Prime :=
  prime_power_pocklington_fast w601P 526 w601Q 2 w601PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w601Window : intervalExcluded (w601N+1) w601U :=
  prime_power_adjacent_window w601P 525 w601Q w601N w601U 10 2
    w601PrimeP w601PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w601Complete : intervalExcluded 2 w601U :=
  intervalExcluded_join _ _ _ _ w600Complete w601Window (by decide +kernel)
theorem gap_at_least_three_w601 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w601U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w601Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w601PrimeQ
#print axioms w601Window
#print axioms gap_at_least_three_w601
end Erdos287
