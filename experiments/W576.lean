module
public import W575
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w576P : Nat := 256890163087
def w576H : Nat := w576P^294
def w576N : Nat := 4*w576H
def w576Q : Nat := w576N+1
def w576U : Nat := 13590*(w576N/5000)
private theorem w576BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w576BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w576BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w576BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w576BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w576BasePrime641 : Nat.Prime 641 := by norm_num
private theorem w576BasePrime30891073 : Nat.Prime 30891073 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,6),(3,1),(251,1),(641,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w576BasePrime2 | exact w576BasePrime3 | exact w576BasePrime251 | exact w576BasePrime641
  · decide +kernel
private theorem w576BasePrime14271675727 : Nat.Prime 14271675727 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(11,1),(30891073,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w576BasePrime2 | exact w576BasePrime3 | exact w576BasePrime7 | exact w576BasePrime11 | exact w576BasePrime30891073
  · decide +kernel
private theorem w576BasePrime256890163087 : Nat.Prime 256890163087 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(14271675727,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w576BasePrime2 | exact w576BasePrime3 | exact w576BasePrime14271675727
  · decide +kernel
theorem w576PrimeP : w576P.Prime := w576BasePrime256890163087
theorem w576PrimeQ : w576Q.Prime :=
  prime_power_pocklington_fast w576P 294 w576Q 2 w576PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w576Window : intervalExcluded (w576N+1) w576U :=
  prime_power_adjacent_window w576P 293 w576Q w576N w576U 10 2
    w576PrimeP w576PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w576Complete : intervalExcluded 2 w576U :=
  intervalExcluded_join _ _ _ _ w575Complete w576Window (by decide +kernel)
theorem gap_at_least_three_w576 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w576U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w576Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w576PrimeQ
#print axioms w576Window
#print axioms gap_at_least_three_w576
end Erdos287
