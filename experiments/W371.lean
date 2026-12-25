module
public import W370
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w371P : Nat := 118857509
def w371H : Nat := w371P^411
def w371N : Nat := 2*w371H
def w371Q : Nat := w371N+1
def w371U : Nat := 13590*(w371N/5000)
private theorem w371BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w371BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w371BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w371BasePrime385901 : Nat.Prime 385901 := by norm_num
private theorem w371BasePrime118857509 : Nat.Prime 118857509 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(11,1),(385901,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w371BasePrime2 | exact w371BasePrime7 | exact w371BasePrime11 | exact w371BasePrime385901
  · decide +kernel
theorem w371PrimeP : w371P.Prime := w371BasePrime118857509
theorem w371PrimeQ : w371Q.Prime :=
  prime_power_pocklington_fast w371P 411 w371Q 2 w371PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w371Window : intervalExcluded (w371N+1) w371U :=
  prime_power_adjacent_window w371P 410 w371Q w371N w371U 5 2
    w371PrimeP w371PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w371Complete : intervalExcluded 2 w371U :=
  intervalExcluded_join _ _ _ _ w370Complete w371Window (by decide +kernel)
theorem gap_at_least_three_w371 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w371U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w371Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w371PrimeQ
#print axioms w371Window
#print axioms gap_at_least_three_w371
end Erdos287
