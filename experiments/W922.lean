module
public import W921
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w922P : Nat := 3555067
def w922H : Nat := w922P^522
def w922N : Nat := 4*w922H
def w922Q : Nat := w922N+1
def w922U : Nat := 13590*(w922N/5000)
private theorem w922BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w922BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w922BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w922BasePrime2657 : Nat.Prime 2657 := by norm_num
private theorem w922BasePrime3555067 : Nat.Prime 3555067 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(223,1),(2657,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w922BasePrime2 | exact w922BasePrime3 | exact w922BasePrime223 | exact w922BasePrime2657
  · decide +kernel
theorem w922PrimeP : w922P.Prime := w922BasePrime3555067
theorem w922PrimeQ : w922Q.Prime :=
  prime_power_pocklington_fast w922P 522 w922Q 2 w922PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w922Window : intervalExcluded (w922N+1) w922U :=
  prime_power_adjacent_window w922P 521 w922Q w922N w922U 10 2
    w922PrimeP w922PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w922Complete : intervalExcluded 2 w922U :=
  intervalExcluded_join _ _ _ _ w921Complete w922Window (by decide +kernel)
theorem gap_at_least_three_w922 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w922U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w922Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w922PrimeQ
#print axioms w922Window
#print axioms gap_at_least_three_w922
end Erdos287
