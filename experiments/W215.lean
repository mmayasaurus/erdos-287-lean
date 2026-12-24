module
public import W214
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w215P : Nat := 8623957432907
def w215H : Nat := w215P^254
def w215N : Nat := 4*w215H
def w215Q : Nat := w215N+1
def w215U : Nat := 13590*(w215N/5000)
private theorem w215BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w215BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w215BasePrime137633 : Nat.Prime 137633 := by norm_num
private theorem w215BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w215BasePrime1627 : Nat.Prime 1627 := by norm_num
private theorem w215BasePrime1080329 : Nat.Prime 1080329 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(83,1),(1627,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w215BasePrime2 | exact w215BasePrime83 | exact w215BasePrime1627
  · decide +kernel
private theorem w215BasePrime8623957432907 : Nat.Prime 8623957432907 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(29,1),(137633,1),(1080329,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w215BasePrime2 | exact w215BasePrime29 | exact w215BasePrime137633 | exact w215BasePrime1080329
  · decide +kernel
theorem w215PrimeP : w215P.Prime := w215BasePrime8623957432907
theorem w215PrimeQ : w215Q.Prime :=
  prime_power_pocklington_fast w215P 254 w215Q 2 w215PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w215Window : intervalExcluded (w215N+1) w215U :=
  prime_power_adjacent_window w215P 253 w215Q w215N w215U 10 2
    w215PrimeP w215PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w215Complete : intervalExcluded 2 w215U :=
  intervalExcluded_join _ _ _ _ w214Complete w215Window (by decide +kernel)
theorem gap_at_least_three_w215 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w215U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w215Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w215PrimeQ
#print axioms w215Window
#print axioms gap_at_least_three_w215
end Erdos287
