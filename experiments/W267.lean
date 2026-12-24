module
public import W266
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w267P : Nat := 12809491
def w267H : Nat := w267P^464
def w267N : Nat := 6*w267H
def w267Q : Nat := w267N+1
def w267U : Nat := 13590*(w267N/5000)
private theorem w267BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w267BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w267BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w267BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w267BasePrime7237 : Nat.Prime 7237 := by norm_num
private theorem w267BasePrime12809491 : Nat.Prime 12809491 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(59,1),(7237,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w267BasePrime2 | exact w267BasePrime3 | exact w267BasePrime5 | exact w267BasePrime59 | exact w267BasePrime7237
  · decide +kernel
theorem w267PrimeP : w267P.Prime := w267BasePrime12809491
theorem w267PrimeQ : w267Q.Prime :=
  prime_power_pocklington_fast w267P 464 w267Q 2 w267PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w267Window : intervalExcluded (w267N+1) w267U :=
  prime_power_adjacent_window w267P 463 w267Q w267N w267U 16 2
    w267PrimeP w267PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w267Complete : intervalExcluded 2 w267U :=
  intervalExcluded_join _ _ _ _ w266Complete w267Window (by decide +kernel)
theorem gap_at_least_three_w267 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w267U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w267Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w267PrimeQ
#print axioms w267Window
#print axioms gap_at_least_three_w267
end Erdos287
