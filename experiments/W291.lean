module
public import W290
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w291P : Nat := 2124223
def w291H : Nat := w291P^522
def w291N : Nat := 4*w291H
def w291Q : Nat := w291N+1
def w291U : Nat := 13590*(w291N/5000)
private theorem w291BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w291BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w291BasePrime354037 : Nat.Prime 354037 := by norm_num
private theorem w291BasePrime2124223 : Nat.Prime 2124223 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(354037,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w291BasePrime2 | exact w291BasePrime3 | exact w291BasePrime354037
  · decide +kernel
theorem w291PrimeP : w291P.Prime := w291BasePrime2124223
theorem w291PrimeQ : w291Q.Prime :=
  prime_power_pocklington_fast w291P 522 w291Q 2 w291PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w291Window : intervalExcluded (w291N+1) w291U :=
  prime_power_adjacent_window w291P 521 w291Q w291N w291U 10 2
    w291PrimeP w291PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w291Complete : intervalExcluded 2 w291U :=
  intervalExcluded_join _ _ _ _ w290Complete w291Window (by decide +kernel)
theorem gap_at_least_three_w291 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w291U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w291Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w291PrimeQ
#print axioms w291Window
#print axioms gap_at_least_three_w291
end Erdos287
