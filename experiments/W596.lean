module
public import W595
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w596P : Nat := 2439973885163
def w596H : Nat := w596P^271
def w596N : Nat := 8*w596H
def w596Q : Nat := w596N+1
def w596U : Nat := 13590*(w596N/5000)
private theorem w596BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w596BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w596BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w596BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w596BasePrime2677 : Nat.Prime 2677 := by norm_num
private theorem w596BasePrime12959 : Nat.Prime 12959 := by norm_num
private theorem w596BasePrime2439973885163 : Nat.Prime 2439973885163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(11,1),(23,1),(139,1),(2677,1),(12959,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w596BasePrime2 | exact w596BasePrime11 | exact w596BasePrime23 | exact w596BasePrime139 | exact w596BasePrime2677 | exact w596BasePrime12959
  · decide +kernel
theorem w596PrimeP : w596P.Prime := w596BasePrime2439973885163
theorem w596PrimeQ : w596Q.Prime :=
  prime_power_pocklington_fast w596P 271 w596Q 2 w596PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w596Window : intervalExcluded (w596N+1) w596U :=
  prime_power_adjacent_window w596P 270 w596Q w596N w596U 21 2
    w596PrimeP w596PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w596Complete : intervalExcluded 2 w596U :=
  intervalExcluded_join _ _ _ _ w595Complete w596Window (by decide +kernel)
theorem gap_at_least_three_w596 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w596U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w596Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w596PrimeQ
#print axioms w596Window
#print axioms gap_at_least_three_w596
end Erdos287
