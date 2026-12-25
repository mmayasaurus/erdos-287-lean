module
public import W381
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w382P : Nat := 6623080912633
def w382H : Nat := w382P^259
def w382N : Nat := 6*w382H
def w382Q : Nat := w382N+1
def w382U : Nat := 13590*(w382N/5000)
private theorem w382BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w382BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w382BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w382BasePrime14629 : Nat.Prime 14629 := by norm_num
private theorem w382BasePrime992843 : Nat.Prime 992843 := by norm_num
private theorem w382BasePrime6623080912633 : Nat.Prime 6623080912633 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(19,1),(14629,1),(992843,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w382BasePrime2 | exact w382BasePrime3 | exact w382BasePrime19 | exact w382BasePrime14629 | exact w382BasePrime992843
  · decide +kernel
theorem w382PrimeP : w382P.Prime := w382BasePrime6623080912633
theorem w382PrimeQ : w382Q.Prime :=
  prime_power_pocklington_fast w382P 259 w382Q 2 w382PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w382Window : intervalExcluded (w382N+1) w382U :=
  prime_power_adjacent_window w382P 258 w382Q w382N w382U 16 2
    w382PrimeP w382PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w382Complete : intervalExcluded 2 w382U :=
  intervalExcluded_join _ _ _ _ w381Complete w382Window (by decide +kernel)
theorem gap_at_least_three_w382 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w382U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w382Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w382PrimeQ
#print axioms w382Window
#print axioms gap_at_least_three_w382
end Erdos287
