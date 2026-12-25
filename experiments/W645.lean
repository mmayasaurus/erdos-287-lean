module
public import W644
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w645P : Nat := 18072161
def w645H : Nat := w645P^464
def w645N : Nat := 6*w645H
def w645Q : Nat := w645N+1
def w645U : Nat := 13590*(w645N/5000)
private theorem w645BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w645BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w645BasePrime112951 : Nat.Prime 112951 := by norm_num
private theorem w645BasePrime18072161 : Nat.Prime 18072161 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,5),(5,1),(112951,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w645BasePrime2 | exact w645BasePrime5 | exact w645BasePrime112951
  · decide +kernel
theorem w645PrimeP : w645P.Prime := w645BasePrime18072161
theorem w645PrimeQ : w645Q.Prime :=
  prime_power_pocklington_fast w645P 464 w645Q 2 w645PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w645Window : intervalExcluded (w645N+1) w645U :=
  prime_power_adjacent_window w645P 463 w645Q w645N w645U 16 2
    w645PrimeP w645PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w645Complete : intervalExcluded 2 w645U :=
  intervalExcluded_join _ _ _ _ w644Complete w645Window (by decide +kernel)
theorem gap_at_least_three_w645 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w645U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w645Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w645PrimeQ
#print axioms w645Window
#print axioms gap_at_least_three_w645
end Erdos287
