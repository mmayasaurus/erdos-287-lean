module
public import W463
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w464P : Nat := 4241723
def w464H : Nat := w464P^503
def w464N : Nat := 6*w464H
def w464Q : Nat := w464N+1
def w464U : Nat := 13590*(w464N/5000)
private theorem w464BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w464BasePrime227 : Nat.Prime 227 := by norm_num
private theorem w464BasePrime9343 : Nat.Prime 9343 := by norm_num
private theorem w464BasePrime4241723 : Nat.Prime 4241723 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(227,1),(9343,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w464BasePrime2 | exact w464BasePrime227 | exact w464BasePrime9343
  · decide +kernel
theorem w464PrimeP : w464P.Prime := w464BasePrime4241723
theorem w464PrimeQ : w464Q.Prime :=
  prime_power_pocklington_fast w464P 503 w464Q 2 w464PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w464Window : intervalExcluded (w464N+1) w464U :=
  prime_power_adjacent_window w464P 502 w464Q w464N w464U 16 2
    w464PrimeP w464PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w464Complete : intervalExcluded 2 w464U :=
  intervalExcluded_join _ _ _ _ w463Complete w464Window (by decide +kernel)
theorem gap_at_least_three_w464 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w464U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w464Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w464PrimeQ
#print axioms w464Window
#print axioms gap_at_least_three_w464
end Erdos287
