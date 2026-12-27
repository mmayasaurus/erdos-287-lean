module
public import W965
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w966P : Nat := 4531908371
def w966H : Nat := w966P^355
def w966N : Nat := 8*w966H
def w966Q : Nat := w966N+1
def w966U : Nat := 13590*(w966N/5000)
private theorem w966BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w966BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w966BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w966BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w966BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w966BasePrime15907 : Nat.Prime 15907 := by norm_num
private theorem w966BasePrime1113491 : Nat.Prime 1113491 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(7,1),(15907,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w966BasePrime2 | exact w966BasePrime5 | exact w966BasePrime7 | exact w966BasePrime15907
  · decide +kernel
private theorem w966BasePrime4531908371 : Nat.Prime 4531908371 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(11,1),(37,1),(1113491,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w966BasePrime2 | exact w966BasePrime5 | exact w966BasePrime11 | exact w966BasePrime37 | exact w966BasePrime1113491
  · decide +kernel
theorem w966PrimeP : w966P.Prime := w966BasePrime4531908371
theorem w966PrimeQ : w966Q.Prime :=
  prime_power_pocklington_fast w966P 355 w966Q 2 w966PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w966Window : intervalExcluded (w966N+1) w966U :=
  prime_power_adjacent_window w966P 354 w966Q w966N w966U 21 2
    w966PrimeP w966PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w966Complete : intervalExcluded 2 w966U :=
  intervalExcluded_join _ _ _ _ w965Complete w966Window (by decide +kernel)
theorem gap_at_least_three_w966 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w966U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w966Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w966PrimeQ
#print axioms w966Window
#print axioms gap_at_least_three_w966
end Erdos287
